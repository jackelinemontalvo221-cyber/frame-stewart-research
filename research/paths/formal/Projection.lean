module

public import Shuffle

@[expose] public section

/-!
# Physical projections on their exact peg sets

For each group the available pegs are the two endpoints and the
auxiliary pegs of this group and all later groups. The compact list
uses just these pegs and consecutive disk ranks starting at zero.
Mapping every compact move back recovers exactly the filtered physical
list. Both directions of the characterization concern the whole list
of moves, including the order of the two independently chosen sides.
-/

namespace Hanoi.Replay.Projection
open Essential Budget Propagation FirstSplit Metric Arranged Endpoints Converse Shuffle Schedule

set_option autoImplicit false

variable {n p i t q : Nat} {m : Fin n}

variable {a : Column n p} {f : Fin q → Fin p} {c : Board n p}
  {b : Board a.disks.length q} {zs : List (Move n p)}

/-- Restore physical disk and peg labels, without changing action order. -/
def restore (a : Column n p) (f : Fin q → Fin p) (z : Move a.disks.length q) : Move n p :=
  (a.disks.get z.1, f z.2)

private theorem update (nd : a.disks.Nodup)
    (same : ∀ d, c (a.disks.get d) = f (b d)) (e : Fin a.disks.length) (Z : Fin q) :
    ∀ d, place c (a.disks.get e) (f Z) (a.disks.get d) = f (place b e Z d) := by
  intro d
  by_cases eq : d = e
  · subst d
    simp [place]
  have ne : a.disks.get d ≠ a.disks.get e :=
    fun h => eq (Fin.ext (nd.eq_of_getElem_eq d.isLt e.isLt h))
  simp only [place,ne,ite_false,eq,same]

private theorem run_map (nd : a.disks.Nodup)
    (same : ∀ d, c (a.disks.get d) = f (b d)) (ys : List (Move a.disks.length q)) :
    ∀ d, run c (ys.map (restore a f)) (a.disks.get d) = f (run b ys d) := by
  induction ys generalizing c b with
  | nil => exact same
  | cons y ys ih => exact ih (update nd same y.1 y.2)

private theorem compact
    (asc : a.disks.Pairwise (· < ·)) (legal : LegalPath c zs)
    (same : ∀ d, c (a.disks.get d) = f (b d))
    (allowed : ∀ z ∈ zs, z.1 ∈ a.disks → ∃ Z, f Z = z.2) :
    ∃ ys : List (Move a.disks.length q), LegalPath b ys ∧
      (∀ d, run c zs (a.disks.get d) = f (run b ys d)) ∧ ys.map (restore a f) = track a zs := by
  induction zs generalizing c b with
  | nil => exact ⟨[],trivial,same,rfl⟩
  | cons z zs ih =>
    have tail : ∀ y ∈ zs, y.1 ∈ a.disks → ∃ Z, f Z = y.2 :=
      fun y hy => allowed _ (List.mem_cons_of_mem _ hy)
    by_cases kept : z.1 ∈ a.disks
    · obtain ⟨e,rank⟩ := List.mem_iff_get.mp kept
      obtain ⟨Z,peg⟩ := allowed _ List.mem_cons_self kept
      have step : Legal b (e,Z) := by
        refine ⟨?_,?_⟩
        · intro eq
          apply legal.1.1
          rw [← rank,same,show b e = Z from eq,peg]
        · intro d lt
          have below : a.disks.get d < a.disks.get e :=
            List.pairwise_iff_getElem.mp asc _ _ d.isLt e.isLt lt
          rw [rank] at below
          obtain ⟨src,dst⟩ := legal.1.2 _ below
          rw [← rank,same,same] at src
          rw [same,← peg] at dst
          exact ⟨fun e => src (congrArg f e),fun e => dst (congrArg f e)⟩
      have next := update (asc.imp Fin.ne_of_lt) same e Z
      rw [rank,peg] at next
      obtain ⟨ys,ly,final,eq⟩ := ih legal.2 next tail
      refine ⟨(e,Z)::ys,⟨step,ly⟩,final,?_⟩
      rw [List.map_cons,eq]
      rw [show restore a f (e,Z) = z from Prod.ext rank peg]
      simp [track,kept]
    · have next : ∀ d, place c z.1 z.2 (a.disks.get d) = f (b d) := by
        intro d
        have ne : a.disks.get d ≠ z.1 := fun e => kept (e ▸ a.disks.get_mem d)
        simp only [place,ne,ite_false,same]
      obtain ⟨ys,ly,final,eq⟩ := ih legal.2 next tail
      exact ⟨ys,ly,final,by rw [eq]; simp [track,kept]⟩

variable {S T : Fin p} {l r cs : List (Column n p)}

/-- The physical peg set of a component, with later columns r. -/
def pegs (S T : Fin p) (a : Column n p) (r : List (Column n p)) :=
  S :: T :: (a :: r).map Column.peg

/-- The precise projection is a shortest transfer on the effective
number of pegs. The inverse relabeling reproduces every physical move. -/
def Minimum (S T : Fin p) (a : Column n p) (r : List (Column n p))
    (zs : List (Move n p)) : Prop :=
  a.disks.Pairwise (· < ·) ∧
  ∃ (f : Fin (a.index+3) → Fin p) (s y : Fin (a.index+3))
      (ys : List (Move a.disks.length (a.index+3))),
    (∀ u v, f u = f v → u = v) ∧
    (∀ Z, Z ∈ pegs S T a r ↔ ∃ u, f u = Z) ∧
    f s = S ∧ f y = a.peg ∧ s ≠ y ∧
    LegalPath (fun _ => s) ys ∧ run (fun _ => s) ys = (fun _ => y) ∧
    ys.length = frameStewart (a.index+3) a.disks.length ∧ ys.map (restore a f) = zs

theorem Minimum.transfer (h : Minimum S T a r zs) : Transfer S a zs := by
  obtain ⟨asc,f,s,y,ys,_,_,src,dst,_,_,finish,cost,rfl⟩ := h
  refine ⟨by rw [List.length_map,cost,frameStewart_distance],?_⟩
  intro d hd
  obtain ⟨e,rfl⟩ := List.mem_iff_get.mp hd
  have runEq := run_map (a := a) (b := fun _ => s) (c := fun _ => S) (f := f)
    (asc.imp Fin.ne_of_lt) (fun _ => src.symm) ys e
  rw [runEq,finish]
  exact dst

private theorem index (ord : Ordered (l ++ a :: r) n t c) : a.index = r.length := by
  have eq := congrArg List.reverse ord.indices
  simp only [List.map_append,List.map_cons,List.reverse_append,List.reverse_cons,
    List.reverse_reverse,List.append_assoc,List.singleton_append] at eq
  have size := congrArg List.length eq
  simp only [List.length_append,List.length_reverse,List.length_map,List.length_cons,
    List.length_range] at size
  have get := congrArg (fun xs : List Nat => xs[r.length]?) eq
  simp only [List.getElem?_append_right
    (by simp : (r.map Column.index).reverse.length ≤ r.length), List.length_reverse,
    List.length_map,Nat.sub_self,List.getElem?_cons_zero,
    List.getElem?_range (by omega : r.length < p-2)] at get
  exact Option.some.inj get

private theorem uniquePegs (ne : S ≠ T) (ex : Exact (l ++ a :: r) S T c) :
    (pegs S T a r).Nodup := by
  have off (Z : Fin p) (h : Z ∈ (a :: r).map Column.peg) : Z ≠ S ∧ Z ≠ T := by
    apply (ex.pegs Z).mp
    rw [List.map_append]
    exact List.mem_append_right _ h
  have nd := ex.distinct
  rw [List.map_append] at nd
  refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,(List.nodup_append.mp nd).2.1⟩⟩
  · intro h
    exact (List.mem_cons.mp h).elim ne (fun hz => (off S hz).1 rfl)
  · exact fun hz => (off T hz).2 rfl

private theorem number {ps : List (Fin p)} (nd : ps.Nodup) (len : ps.length = q) :
    ∃ f : Fin q → Fin p, (∀ u v, f u = f v → u = v) ∧ (∀ Z, Z ∈ ps ↔ ∃ u, f u = Z) := by
  subst q
  exact ⟨ps.get,fun u v h => Fin.ext (nd.eq_of_getElem_eq u.isLt v.isLt h),
    fun _ => List.mem_iff_get⟩

private theorem available {level : Nat}
    (ord : Ordered (l ++ a :: r) n t c) (ex : Exact (l ++ a :: r) S T c)
    (time : Timed level zs (l ++ a :: r)) (z : Move n p) (hz : z ∈ zs)
    (keep : z.1 ∈ a.disks) : z.2 ∈ pegs S T a r := by
  by_cases first : z.2 = S
  · exact List.mem_cons.mpr (.inl first)
  by_cases last : z.2 = T
  · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl last))
  have hit := (ex.pegs z.2).mpr ⟨first,last⟩
  rw [List.map_append,List.mem_append] at hit
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hit.resolve_left ?_))
  intro early
  obtain ⟨u,hu,peg⟩ := List.mem_map.mp early
  have before : u ∈ l ++ a :: r := List.mem_append_left _ hu
  have head : u.bottom ∈ listed l := List.mem_flatMap.mpr ⟨u,hu,(ord.columns u before).1⟩
  have tail : z.1 ∈ listed (a :: r) := List.mem_flatMap.mpr ⟨a,List.mem_cons_self,keep⟩
  have sorted := ord.sorted
  rw [show listed (l ++ a :: r) = listed l ++ listed (a :: r) from by simp [listed]] at sorted
  have lt := (List.pairwise_append.mp sorted).2.2 _ head _ tail
  exact (time.groups u before).off z hz lt peg.symm

/-- At a specified position in the ordered list of columns, the
physical actions are exactly the lifted compact transfer. -/
theorem ofTiming {level : Nat} (ne : S ≠ T) (legal : LegalPath (fun _ => S) zs)
    (ord : Ordered (l ++ a :: r) n t (run (fun _ => S) zs))
    (ex : Exact (l ++ a :: r) S T (run (fun _ => S) zs))
    (time : Timed level zs (l ++ a :: r)) : Minimum S T a r (track a zs) := by
  have ha : a ∈ l ++ a :: r := by simp
  have size : (pegs S T a r).length = a.index+3 := by simp [pegs,index ord]
  obtain ⟨peg,inj,image⟩ := number (uniquePegs ne ex) size
  obtain ⟨s,src⟩ := (image S).mp List.mem_cons_self
  obtain ⟨y,dst⟩ := (image a.peg).mp (by simp [pegs])
  have sy : s ≠ y := by
    intro e
    have apart := ((ex.pegs _).mp (List.mem_map_of_mem ha)).1
    exact apart (dst.symm.trans ((congrArg peg e.symm).trans src))
  have asc : a.disks.Pairwise (· < ·) := by
    have all := ord.sorted
    rw [show listed (l ++ a :: r) = listed l ++ (a.disks ++ listed r) from by simp [listed]]
      at all
    exact (List.pairwise_append.mp (List.pairwise_append.mp all).2.1).1
  have off (z : Move n p) (hz : z ∈ zs) (hd : z.1 ∈ a.disks) : ∃ Z, peg Z = z.2 :=
    (image _).mp (available ord ex time z hz hd)
  obtain ⟨ys,valid,final,eq⟩ := compact (b := fun _ => s) (f := peg)
    asc legal (fun _ => src.symm) off
  refine ⟨asc,peg,s,y,ys,inj,image,src,dst,sy,valid,?_,?_,eq⟩
  · funext d
    apply inj
    rw [← final, (ord.columns a ha).2.2.1 _ (a.disks.get_mem d)]
    exact dst.symm
  · rw [← frameStewart_distance,← (time.groups a ha).price]
    change ys.length = (track a zs).length
    rw [← eq,List.length_map]

/-- Projection of a side on the exact available pegs of every group.
The move lists on the compact boards are existential choices. -/
structure Choice (S T : Fin p) (m : Fin n) (cs : List (Column n p))
    (zs : List (Move n p)) : Prop where
  legal : LegalPath (fun _ => S) zs
  idle : ¬ Visits zs m
  components : ∀ l a r, cs = l ++ a :: r → Minimum S T a r (track a zs)

theorem Choice.side (choice : Choice S T m cs zs) : Side S m cs zs := by
  refine ⟨choice.legal,choice.idle,?_⟩
  intro a ha
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp ha
  exact (choice.components l a r eq).transfer

/-- Any physically legal interleaving keeping the supplied action list
of each column is a valid choice. -/
theorem interleave {plan : Column n p → List (Move n p)}
    (moves : ∀ l a r, cs = l ++ a :: r → Minimum S T a r (plan a))
    (legal : LegalPath (fun _ => S) zs) (idle : ¬ Visits zs m)
    (keep : ∀ a ∈ cs, track a zs = plan a) : Choice S T m cs zs := by
  refine ⟨legal,idle,?_⟩
  intro l a r eq
  rw [keep a (by rw [eq]; simp)]
  exact moves l a r eq

section Physical

variable {P X : Fin (i+3)} {xs : List (Move n (i+3))} {board : Board n (i+3)}
  {columns : List (Column n (i+3))}

/-- Upgrade the numerical terminal and length tests to actual
shortest-path projections on the reduced peg sets. -/
theorem projected (level : 1 ≤ t) (ne : P ≠ X) (last : m.val+1 = n)
    (ord : Ordered columns n t board) (ex : Exact columns P X board)
    (s : Side P m columns xs) : Choice P X m columns xs := by
  have metric := s.metric level ne last ord ex
  have cell := (Admissible.ofExact ne (by omega) ord ex).cell
  have physical : Ordered columns n t (run (fun _ => P) xs) := by
    refine ⟨ord.indices,ord.sorted,ord.ranks,?_⟩
    intro a ha
    obtain ⟨tip,greatest,_,sizes⟩ := ord.columns a ha
    refine ⟨tip,greatest,?_,sizes⟩
    intro d hd
    rw [← track_end _ _ hd]
    exact (s.projected a ha).goal d hd
  have physicalEx := exactColumns metric cell.1 cell.2 (by omega) physical
  obtain ⟨cs,ord',ex',time⟩ := Timing.half (by omega) cell.1 cell.2 metric
  have same := uniqueColumns ord' ex' physical physicalEx (.inr rfl)
  subst cs
  refine ⟨s.legal,s.idle,?_⟩
  rintro l a r rfl
  exact ofTiming ne s.legal physical physicalEx time

/-- Complete move-list characterization by independent shortest transfers
and their legal interleavings. The common midpoint data are shared,
but no interleaving order or subpath choice is shared across sides. -/
theorem characterize {moves : List (Move n (i+3))}
    (level : 3 ≤ t) (lo : start i t ≤ n) (hi : n ≤ start i (t+1))
    (ne : P ≠ X) (last : m.val+1 = n) :
    (LegalPath (fun _ => P) moves ∧ run (fun _ => P) moves = (fun _ => X) ∧
      moves.length = frameStewart (i+3) n) ↔
    ∃ c cs left back, Ordered cs n (t-2) c ∧ Exact cs P X c ∧
      Choice P X m cs left ∧ Choice X P m cs back ∧
      moves = left ++ (m,X) :: retrace (fun _ => X) back := by
  rw [Shuffle.characterize level lo hi ne last]
  constructor
  · rintro ⟨c,cs,left,back,o,e,s,r,eq⟩
    have opposite : Exact cs X P c :=
      ⟨e.distinct,fun Z => (e.pegs Z).trans and_comm,e.fibres,e.order,e.interval⟩
    exact ⟨c,cs,left,back,o,e,projected (by omega) ne last o e s,
      projected (by omega) ne.symm last o opposite r,eq⟩
  · rintro ⟨c,cs,left,back,o,e,s,r,eq⟩
    exact ⟨c,cs,left,back,o,e,s.side,r.side,eq⟩

end Physical

end Hanoi.Replay.Projection
