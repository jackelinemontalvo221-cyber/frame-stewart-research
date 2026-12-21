module

public import Unique
public import Timing

@[expose] public section

/-!
# Interleavings and the independent choice of the two sides

The projection to a column is the actual filtered list of moves
with disk and peg labels unchanged. Legality is checked in the ambient
path. An arbitrary legal interleaving of the given projected transfers
has the same cost and the same cut board.

The second side starts at the other tower. We reverse it explicitly
to retain the precise move list of the resulting full transfer.
-/

namespace Hanoi.Replay.Shuffle
open Essential Budget Propagation FirstSplit Metric Arranged Endpoints Converse

set_option autoImplicit false

variable {n p i t : Nat} {P X : Fin (i+3)} {m : Fin n}
  {xs ys : List (Move n (i+3))}

section Reverse

variable {c : Board n p} {zs ws : List (Move n p)}

/-- Undo the actions in reverse order, using the actual former pegs. -/
def retrace (c : Board n p) : List (Move n p) → List (Move n p)
  | [] => []
  | a :: zs => retrace (place c a.1 a.2) zs ++ [(a.1,c a.1)]

theorem retrace_append (c : Board n p) (zs ws : List (Move n p)) :
    retrace c (zs ++ ws) = retrace (run c zs) ws ++ retrace c zs := by
  induction zs generalizing c with
  | nil => simp [retrace, run]
  | cons z zs ih =>
    simp only [List.cons_append, retrace, run, ih, List.append_assoc]

theorem retrace_ranks (c : Board n p) (zs : List (Move n p)) :
    (retrace c zs).map Prod.fst = (zs.map Prod.fst).reverse := by
  induction zs generalizing c with
  | nil => rfl
  | cons z zs ih => simp [retrace,ih]

theorem retrace_length (c : Board n p) (zs : List (Move n p)) :
    (retrace c zs).length = zs.length := by
  simpa using congrArg List.length (retrace_ranks c zs)

theorem retrace_visits (c : Board n p) (zs : List (Move n p)) (d : Fin n) :
    Visits (retrace c zs) d ↔ Visits zs d := by
  change (∃ z ∈ retrace c zs, z.1 = d) ↔ ∃ z ∈ zs, z.1 = d
  rw [← List.mem_map (f := Prod.fst), ← List.mem_map (f := Prod.fst),
    retrace_ranks,List.mem_reverse]

theorem retrace_path (legal : LegalPath c zs) :
    LegalPath (run c zs) (retrace c zs) ∧
      run (run c zs) (retrace c zs) = c ∧ retrace (run c zs) (retrace c zs) = zs := by
  induction zs generalizing c with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨good,last,again⟩ := ih legal.2
    obtain ⟨valid,undoStep⟩ := undo _ _ legal.1
    rw [retrace,run,legalPath_append,run_append,retrace_append,last,again]
    exact ⟨⟨good,valid,trivial⟩,undoStep,by simp [retrace,place]⟩

end Reverse

/-- Disks smaller than the pivot must have the same positions on the
two sides. No synchronization of the internal schedules is needed. -/
theorem combine (forward : MetricHalf i P X m xs) (backward : MetricHalf i X P m ys)
    (agree : ∀ d < m, run (fun _ => P) xs d = run (fun _ => X) ys d) :
    let moves := xs ++ (m,X) :: retrace (fun _ => X) ys
    LegalPath (fun _ => P) moves ∧ run (fun _ => P) moves = (fun _ => X) ∧
      moves.length = frameStewart (i+3) n := by
  have same : place (run (fun _ => P) xs) m X = run (fun _ => X) ys := by
    funext d
    by_cases eq : d = m
    · subst d
      simp [place,backward.source]
    have last := forward.last
    simp [place,eq,agree d (by omega)]
  obtain ⟨valid,done,_⟩ := retrace_path ((legalPath_append ..).mp backward.legal).1
  obtain ⟨leg,step,_⟩ := (legalPath_append ..).mp forward.legal
  dsimp only
  refine ⟨(legalPath_append ..).mpr ⟨leg,step,?_⟩,?_,?_⟩
  · rw [same]
    exact valid
  · rw [run_append,run,same,done]
  · have equal := forward.value.symm.trans backward.value
    rw [List.length_append,List.length_cons,retrace_length,forward.value]
    omega

/-- The converse with exact equality of the original move list. -/
theorem decompose {moves : List (Move n (i+3))} (last : m.val+1 = n) (ne : P ≠ X)
    (legal : LegalPath (fun _ => P) moves) (finish : run (fun _ => P) moves = (fun _ => X))
    (length : moves.length = frameStewart (i+3) n) :
    ∃ left back, MetricHalf i P X m left ∧ MetricHalf i X P m back ∧
      (∀ d < m, run (fun _ => P) left d = run (fun _ => X) back d) ∧
      moves = left ++ (m,X) :: retrace (fun _ => X) back := by
  obtain ⟨left,right,_,eq,idle,h,_⟩ := splitFull last ne legal finish length
  subst moves
  let b := place (run (fun _ => P) left) m X
  have good : LegalPath b right := ((legalPath_append ..).mp legal).2.2
  have endAt : run b right = fun _ => X := by rw [run_append,run] at finish; exact finish
  obtain ⟨valid,final,again⟩ := retrace_path good
  rw [endAt] at valid final again
  have back : MetricHalf i X P m (retrace b right) := by
    refine ⟨last,fun seen => idle ((retrace_visits _ _ _).mp seen),?_,?_⟩
    · rw [legalPath_append,final]
      have step := ((legalPath_append ..).mp legal).2.1
      have rev : Legal b (m,P) := by
        simpa only [h.source] using (undo _ _ step).1
      exact ⟨valid,rev,trivial⟩
    · rw [List.length_append,List.length_cons,h.value] at length
      rw [retrace_length,h.cost]
      omega
  refine ⟨left,_,h,back,?_,by rw [again]⟩
  intro d lt
  rw [final]
  simp [b,place,Fin.ne_of_lt lt]

section Projections

variable {zs : List (Move n p)} {d : Fin n} {S : Fin p}
  {cs : List (Column n p)} {a : Column n p} {c : Board n p}

/-- Projection retaining the physical labels of all pegs and disks. -/
def track (a : Column n p) (zs : List (Move n p)) :=
  zs.filter (fun z => decide (z.1 ∈ a.disks))

/-- Running only this group's moves preserves the final position of
each of its disks. Legality is imposed on the ambient sequence. -/
theorem track_end (c : Board n p) (zs : List (Move n p)) (hd : d ∈ a.disks) :
    run c (track a zs) d = run c zs d := by
  suffices same : ∀ b : Board n p, b d = c d → run b (track a zs) d = run c zs d from
    same c rfl
  induction zs generalizing c with
  | nil => exact fun _ e => e
  | cons z zs ih =>
    intro b e
    by_cases kept : z.1 ∈ a.disks
    · simp only [track,List.filter_cons,decide_eq_true kept,ite_true,run]
      exact ih _ _ (by simp [place,e])
    · have ne : d ≠ z.1 := fun eq => kept (eq ▸ hd)
      simp only [track,List.filter_cons,decide_eq_false kept,Bool.false_eq_true,ite_false,run]
      exact ih _ _ (by simp [place,e,ne])

/-- A projected transfer has the given price and ends with the
entire group on its prescribed peg. -/
structure Transfer (S : Fin p) (a : Column n p) (zs : List (Move n p)) : Prop where
  price : zs.length = distance a.index a.disks.length
  goal : ∀ d ∈ a.disks, run (fun _ => S) zs d = a.peg

/-- A side consists of all non-pivot moves, with a prescribed transfer
on each column. -/
structure Side (S : Fin p) (m : Fin n) (cs : List (Column n p))
    (zs : List (Move n p)) : Prop where
  legal : LegalPath (fun _ => S) zs
  idle : ¬ Visits zs m
  projected : ∀ a ∈ cs, Transfer S a (track a zs)

/-- Any legal interleaving that preserves the given action lists
in each group, and contains no pivot move, has these projections. -/
theorem interleave {group : Column n p → List (Move n p)}
    (valid : ∀ a ∈ cs, Transfer S a (group a))
    (legal : LegalPath (fun _ => S) zs) (idle : ¬ Visits zs m)
    (keep : ∀ a ∈ cs, track a zs = group a) : Side S m cs zs := by
  refine ⟨legal,idle,?_⟩
  intro a ha
  rw [keep a ha]
  exact valid a ha

theorem Side.at_cut (s : Side S m cs zs) (ord : Ordered cs n t c)
    (last : m.val+1 = n) (lt : d < m) : run (fun _ => S) zs d = c d := by
  obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp ((ord.ranks d).mpr (by omega))
  rw [← track_end _ _ hd, (s.projected b hb).goal d hd, (ord.columns b hb).2.2.1 d hd]

theorem Side.ofTimed {t₀ : Nat} (legal : LegalPath (fun _ => S) zs) (idle : ¬ Visits zs m)
    (ord : Ordered cs n t (run (fun _ => S) zs)) (time : Schedule.Timed t₀ zs cs) :
    Side S m cs zs := by
  refine ⟨legal,idle,?_⟩
  intro b hb
  refine ⟨(time.groups b hb).price,?_⟩
  intro d hd
  rw [track_end _ _ hd]
  exact (ord.columns b hb).2.2.1 d hd

private theorem charge_append {l r : List (Fin n)} (zs : List (Move n p))
    (h : (l ++ r).Nodup) : movesOf (l ++ r) zs = movesOf l zs + movesOf r zs := by
  induction l with
  | nil => simp [movesOf]
  | cons d ds ih =>
    have lp := (List.nodup_append.mp h).1
    rw [List.cons_append,movesOf_cons zs d (ds ++ r) h,movesOf_cons _ _ _ lp,
      ih (List.nodup_cons.mp h).2,Nat.add_assoc]

private theorem charge_groups (s : Side S m cs zs) (uniq : (listed cs).Nodup) :
    movesOf (listed cs) zs = totalPrice cs := by
  induction cs with
  | nil => simp [totalPrice,listed,movesOf]
  | cons b cs ih =>
    change (b.disks ++ listed cs).Nodup at uniq
    obtain ⟨_,rest,_⟩ := List.nodup_append.mp uniq
    have suffix : Side S m cs zs :=
      ⟨s.legal,s.idle,fun a ha => s.projected _ (List.mem_cons_of_mem _ ha)⟩
    have first : movesOf b.disks zs = b.price := by
      rw [movesOf,List.countP_eq_length_filter,Column.price,← frameStewart_distance]
      exact (s.projected _ List.mem_cons_self).price
    change movesOf (b.disks ++ listed cs) zs = b.price + totalPrice cs
    rw [charge_append zs uniq, first, ih suffix rest]

/-- The filtered lengths partition the actual action list. -/
theorem Side.length (s : Side S m cs zs) (ord : Ordered cs n t c) (last : m.val+1 = n) :
    zs.length = totalPrice cs := by
  have uniq := ord.sorted.imp Fin.ne_of_lt
  have all : zs.filter (fun z => decide (z.1 ∈ listed cs)) = zs := by
    apply List.filter_eq_self.mpr
    intro z hz
    have ne : z.1 ≠ m := fun eq => s.idle ⟨z,hz,eq⟩
    exact decide_eq_true ((ord.ranks _).mpr (by omega))
  simpa only [movesOf,List.countP_eq_length_filter,all] using charge_groups s uniq

end Projections

section Physical

variable {c : Board n (i+3)} {cs : List (Column n (i+3))}

private theorem opposite (ex : Exact cs P X c) : Exact cs X P c :=
  ⟨ex.distinct,fun Z => (ex.pegs Z).trans and_comm,ex.fibres,ex.order,ex.interval⟩

/-- The sum of the projected prices is the correct half budget for
every admissible midpoint. A realizing transfer supplies one calibrated
list of projections with exactly this code. -/
theorem price (level : 1 ≤ t) (ne : P ≠ X) (last : m.val+1 = n)
    (ord : Ordered cs n t c) (ex : Exact cs P X c) :
    distance i n = 2 * totalPrice cs + 1 := by
  have data := Admissible.ofExact ne (by omega) ord ex
  obtain ⟨left,_,ds,h,ordD,exD,eq,_⟩ := realized data level last
  have same := uniqueColumns ordD exD ord ex (.inl eq)
  subst ds
  obtain ⟨es,ordE,exE,time⟩ := Timing.half (by omega) data.cell.1 data.cell.2 h
  have same := uniqueColumns ordE exE ordD exD (.inr rfl)
  subst es
  have side := Side.ofTimed ((legalPath_append ..).mp h.legal).1 h.idle ordD time
  rw [h.cost,side.length ordD last]

/-- A legal shuffle with the stated projected prices is a shortest half. -/
theorem Side.metric (s : Side P m cs xs) (level : 1 ≤ t) (ne : P ≠ X)
    (last : m.val+1 = n) (ord : Ordered cs n t c) (ex : Exact cs P X c) :
    MetricHalf i P X m xs := by
  have source := run_stationary (fun _ => P) m xs
    (fun z hz e => s.idle ⟨z,hz,e⟩)
  refine ⟨last,s.idle,(legalPath_append ..).mpr ⟨s.legal,?_,trivial⟩,?_⟩
  · refine ⟨fun e => ne (source.symm.trans e),?_⟩
    intro d lt
    change d < m at lt
    change run (fun _ => P) xs d ≠ run (fun _ => P) xs m ∧ run (fun _ => P) xs d ≠ X
    obtain ⟨a,ha,hd⟩ := List.mem_flatMap.mp ((ord.ranks d).mpr (by omega))
    rw [source,s.at_cut ord last lt,(ord.columns a ha).2.2.1 d hd]
    exact (ex.pegs _).mp (List.mem_map_of_mem ha)
  · rw [s.length ord last,price level ne last ord ex]

/-- Left and right projections can be chosen independently, subject
only to their common labeled midpoint and legality on each side. -/
theorem pair (level : 1 ≤ t) (ne : P ≠ X) (last : m.val+1 = n)
    (ord : Ordered cs n t c) (ex : Exact cs P X c)
    (front : Side P m cs xs) (back : Side X m cs ys) :
    let moves := xs ++ (m,X) :: retrace (fun _ => X) ys
    LegalPath (fun _ => P) moves ∧ run (fun _ => P) moves = (fun _ => X) ∧
      moves.length = frameStewart (i+3) n := by
  refine combine (front.metric level ne last ord ex)
    (back.metric level ne.symm last ord (opposite ex)) ?_
  intro d lt
  exact (front.at_cut ord last lt).trans (back.at_cut ord last lt).symm

/-- Moving the largest disk between the two terminal pegs changes none
of the auxiliary columns. -/
private theorem align {b : Board n (i+3)} (ord : Ordered cs n t b)
    (ex : Exact cs X P b) (last : m.val+1 = n) (src : c m = P)
    (same : ∀ d < m, c d = b d) : Ordered cs n t c ∧ Exact cs P X c := by
  have fibres : ∀ z ∈ cs, ∀ d, d ∈ z.disks ↔ c d = z.peg := by
    intro z hz d
    by_cases dm : d = m
    · subst d
      have off := ((ex.pegs _).mp (List.mem_map_of_mem hz)).2
      have miss : m ∉ z.disks := by
        intro hit
        have low := (ord.ranks m).mp (List.mem_flatMap.mpr ⟨z,hz,hit⟩)
        omega
      simp [src,miss,off.symm]
    rw [same d (by omega)]
    exact ex.fibres z hz d
  have e := opposite ex
  refine ⟨⟨ord.indices,ord.sorted,ord.ranks,?_⟩,e.distinct,e.pegs,fibres,e.order,e.interval⟩
  intro z hz
  obtain ⟨bottom,greatest,_,rest⟩ := ord.columns z hz
  exact ⟨bottom,greatest,fun d => (fibres z hz d).mp,rest⟩

/-- Characterization of the complete minimum move lists. The right
side uses only projected transfers and legality of each interleaving.
In particular there is no assumption of a cost for a whole side. -/
theorem characterize {moves : List (Move n (i+3))}
    (level : 3 ≤ t) (lo : start i t ≤ n) (hi : n ≤ start i (t+1))
    (ne : P ≠ X) (last : m.val+1 = n) :
    (LegalPath (fun _ => P) moves ∧ run (fun _ => P) moves = (fun _ => X) ∧
      moves.length = frameStewart (i+3) n) ↔
    ∃ c cs left back, Ordered cs n (t-2) c ∧ Exact cs P X c ∧
      Side P m cs left ∧ Side X m cs back ∧
      moves = left ++ (m,X) :: retrace (fun _ => X) back := by
  constructor
  · rintro ⟨legal,finish,length⟩
    obtain ⟨left,back,f,g,eq,exactList⟩ := decompose last ne legal finish length
    obtain ⟨front,fo,fe,ft⟩ := Timing.half level lo hi f
    obtain ⟨rear,ro,re,rt⟩ := Timing.half level lo hi g
    obtain ⟨ord,ex⟩ := align ro re last f.source eq
    have same := uniqueColumns fo fe ord ex (.inr rfl)
    subst rear
    exact ⟨_,front,left,back,fo,fe,
      Side.ofTimed ((legalPath_append ..).mp f.legal).1 f.idle fo ft,
      Side.ofTimed ((legalPath_append ..).mp g.legal).1 g.idle ro rt,exactList⟩
  · rintro ⟨c,cs,left,back,ord,ex,front,rear,rfl⟩
    exact pair (by omega) ne last ord ex front rear

end Physical

end Hanoi.Replay.Shuffle
