module

public import Shuffle

@[expose] public section

/-!
# The actual interval of rest around the pivot

For any two auxiliary columns ordered by increasing bottom rank, the
earlier one is already complete *before* the first move of the later
bottom. It stays fixed through the largest-disk move and up to and
including the return move of the later bottom. The result concerns a
single contiguous interval of the original physical list. Both flanks
of that interval consist entirely of smaller ranks.
-/

namespace Hanoi.Replay.Locks
open Essential Budget Propagation FirstSplit Metric Arranged Endpoints Converse Shuffle Schedule

set_option autoImplicit false

variable {n p i t : Nat} {m : Fin n}

variable {S T A B : Fin p} {xs ys moves : List (Move n p)}
  {a b : Column n p} {cs : List (Column n p)} {c : Board n p}

/-- The two moves of e delimit an interval containing the pivot m. -/
def between (m e : Fin n) (T B : Fin p) (L R : List (Move n p)) : List (Move n p) :=
  (e,B) :: (L ++ (m,T) :: (R ++ [(e,T)]))

/-- rank is the one-based number of the later bottom. Every selected
disk is already on A at the start of the interval, and none moves
anywhere in it. The later bottom and the largest disk do not appear
in either of the two intervening lists L and R. -/
def Frozen (S T A B : Fin p) (moves : List (Move n p))
    (selected : Fin n → Prop) (rank : Nat) : Prop :=
  ∃ (m e : Fin n) (pre L R post : List (Move n p)),
    m.val+1 = n ∧ e.val+1 = rank ∧ e < m ∧
    moves = pre ++ between m e T B L R ++ post ∧
    (∀ z ∈ pre, z.1 < e) ∧ (∀ z ∈ post, z.1 < e) ∧
    ¬ Visits (L ++ R) e ∧ ¬ Visits (L ++ R) m ∧
    (∀ d, selected d → ¬ Visits (between m e T B L R) d) ∧
    Throughout (fun board => ∀ d, selected d → board d = A)
      (run (fun _ => S) pre) (between m e T B L R)

private theorem cut (h : About xs b) :
    ∃ pre tail, xs = pre ++ (b.bottom,b.peg) :: tail ∧
      (∀ z ∈ pre, z.1 < b.bottom) ∧ ¬ Visits tail b.bottom := by
  have hit : (b.bottom,b.peg) ∈ xs := by
    have yes : (b.bottom,b.peg) ∈ xs.filter (fun z => decide (z.1 = b.bottom)) :=
      by rw [h.once]; exact List.mem_cons_self
    exact (List.mem_filter.mp yes).1
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp hit
  have early : ∀ z ∈ pre, z.1 < b.bottom :=
    fun z hz => (List.pairwise_append.mp h.pivot).2.2 z hz _ List.mem_cons_self rfl
  have before : pre.filter (fun z => decide (z.1 = b.bottom)) = [] :=
    List.filter_eq_nil_iff.mpr (fun z hz same => Fin.ne_of_lt (early z hz)
      (of_decide_eq_true same))
  have once := h.once
  rw [List.filter_append,before] at once
  simp only [List.nil_append,List.filter_cons,decide_true,ite_true,List.cons.injEq,
    true_and] at once
  refine ⟨pre,tail,rfl,early,?_⟩
  rintro ⟨z,hz,eq⟩
  exact List.filter_eq_nil_iff.mp once z hz (decide_eq_true eq)

private theorem before {j : Nat} (ord : Ordered cs n j c)
    (time : Timed t xs cs) (level : 4 ≤ t)
    (ha : a ∈ cs) (hb : b ∈ cs) (ab : a.bottom < b.bottom) : Before xs a b := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hb
  have prior : a ∈ l := by
    rcases List.mem_append.mp ha with yes | later
    · exact yes
    rcases List.mem_cons.mp later with rfl | next
    · omega
    have asc := ord.sorted
    rw [show listed (l ++ b :: r) = listed l ++ (b.disks ++ listed r) from by simp [listed]]
      at asc
    have cross := (List.pairwise_append.mp (List.pairwise_append.mp asc).2.1).2.2
    have gt := cross _ (ord.columns b (by simp)).1 _
      (List.mem_flatMap.mpr ⟨a,next,(ord.columns a ha).1⟩)
    omega
  exact (List.pairwise_append.mp (time.locks level)).2.2 a prior b List.mem_cons_self

private theorem idle {pre tail : List (Move n p)} (h : Before xs a b)
    (eq : xs = pre ++ (b.bottom,b.peg) :: tail) (d : Fin n) (hd : d ∈ a.disks) :
    ¬ Visits tail d := by
  rw [Before,eq] at h
  have late := (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1
  rintro ⟨z,hz,rfl⟩
  exact late _ hz (Fin.le_refl _) hd

private theorem rank_back (c : Board n p) {e : Fin n}
    (small : ∀ z ∈ xs, z.1 < e) : ∀ z ∈ retrace c xs, z.1 < e := by
  intro z hz
  have hit : z.1 ∈ (retrace c xs).map Prod.fst := List.mem_map_of_mem hz
  rw [retrace_ranks,List.mem_reverse] at hit
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp hit
  exact eq ▸ small y hy

/-- Read an arbitrary pair of columns in a full input list, given
the timed schedules on its two sides. -/
theorem fromSchedules {j : Nat} (last : m.val+1 = n)
    (eq : moves = xs ++ (m,T) :: retrace (fun _ => T) ys)
    (ord : Ordered cs n j c) (level : 4 ≤ t)
    (front : Side S m cs xs) (back : Side T m cs ys)
    (f : Timed t xs cs) (g : Timed t ys cs)
    (ha : a ∈ cs) (hb : b ∈ cs) (ab : a.bottom < b.bottom) :
    Frozen S T a.peg b.peg moves (· ∈ a.disks) (b.bottom.val+1) := by
  have prior := before ord f level ha hb ab
  have later := before ord g level ha hb ab
  have rank := (ord.ranks b.bottom).mp (List.mem_flatMap.mpr ⟨b,hb,(ord.columns b hb).1⟩)
  have bm : b.bottom < m := by omega
  obtain ⟨pre,L,left,small,noL⟩ := cut (f.groups _ hb)
  obtain ⟨endPart,W,right,tiny,noW⟩ := cut (g.groups _ hb)
  let U := run (fun _ => T) endPart
  let V := place U b.bottom b.peg
  let R := retrace V W
  let post := retrace (fun _ => T) endPart
  have was : U b.bottom = T := run_stationary _ _ _
    (fun z hz => Fin.ne_of_lt (tiny z hz))
  have rev : retrace (fun _ => T) ys = R ++ [(b.bottom,T)] ++ post := by
    rw [right,retrace_append,retrace]
    change (R ++ [(b.bottom,U b.bottom)]) ++ post = _
    rw [was]
  have none (d : Fin n) (hd : d ∈ a.disks) :
      ¬ Visits (between m b.bottom T b.peg L R) d := by
    have low := (ord.columns a ha).2.1 d hd
    have nL := idle prior left d hd
    have nR : ¬ Visits R d := fun seen => idle later right d hd ((retrace_visits V W d).mp seen)
    have miss : ¬ Visits ([] : List (Move n p)) d := by simp [Visits]
    simp [between,visits_cons,visits_append,nL,nR,show b.bottom ≠ d by omega,
      show m ≠ d by omega,miss]
  refine ⟨m,b.bottom,pre,L,R,post,last,rfl,bm,?_,small,rank_back _ tiny,?_,?_,none,?_⟩
  · rw [eq,left,rev]
    simp only [between,List.append_assoc,List.cons_append]
  · rw [visits_append]
    exact fun h => h.elim noL (fun v => noW ((retrace_visits _ _ _).mp v))
  · rw [visits_append]
    have first := front.idle
    have second := back.idle
    rw [left,visits_append,visits_cons] at first
    rw [right,visits_append,visits_cons] at second
    exact fun h => h.elim (fun v => first (.inr (.inr v))) (fun v =>
      second (.inr (.inr ((retrace_visits _ _ _).mp v))))
  · apply throughout_of_prefixes
    intro l r split d hd
    have low := (ord.columns a ha).2.1 d hd
    have start := (front.at_cut ord last (show d < m by omega)).trans
      ((ord.columns a ha).2.2.1 d hd)
    have noSuffix : ¬ Visits ((b.bottom,b.peg) :: L) d := by
      rw [visits_cons]
      exact fun h => h.elim (fun e => (show b.bottom ≠ d by omega) e) (idle prior left d hd)
    rw [left,run_append,run_stationary _ d _ (fun z hz e => noSuffix ⟨z,hz,e⟩)] at start
    have noPrefix := none d hd
    rw [split,visits_append] at noPrefix
    rw [run_stationary _ d l (fun z hz e => noPrefix (.inl ⟨z,hz,e⟩))]
    exact start

section Physical

variable {P X : Fin (i+3)} {ms : List (Move n (i+3))}

private theorem clocks {board : Board n (i+3)} {cols : List (Column n (i+3))}
    (level : 4 ≤ t) (lo : start i t ≤ n) (hi : n ≤ start i (t+1))
    (ne : P ≠ X) (last : m.val+1 = n) (ord : Ordered cols n (t-2) board)
    (ex : Exact cols P X board) (side : Side P m cols ms) :
    Ordered cols n (t-2) (run (fun _ => P) ms) ∧
      Exact cols P X (run (fun _ => P) ms) ∧ Timed t ms cols := by
  have metric := side.metric (by omega) ne last ord ex
  have actual : Ordered cols n (t-2) (run (fun _ => P) ms) := by
    refine ⟨ord.indices,ord.sorted,ord.ranks,?_⟩
    intro z hz
    obtain ⟨tip,greatest,_,sizes⟩ := ord.columns z hz
    refine ⟨tip,greatest,?_,sizes⟩
    intro d hd
    rw [← track_end _ _ hd]
    exact (side.projected z hz).goal d hd
  have real := exactColumns metric lo hi (by omega) actual
  obtain ⟨ds,o,e,time⟩ := Timing.half (by omega) lo hi metric
  have eq := uniqueColumns o e actual real (.inr rfl)
  exact ⟨actual,real,eq ▸ time⟩

/-- Simultaneous timing for all pairs of columns on the given transfer.
The board in the conclusion is the actual board immediately before the
central move. The interval in Frozen starts before the later bottom
first moves and includes its last move on the other side. -/
theorem allPairs (level : 4 ≤ t) (lo : start i t ≤ n) (hi : n ≤ start i (t+1))
    (ne : P ≠ X) (legal : LegalPath (fun _ => P) ms)
    (finish : run (fun _ => P) ms = (fun _ => X))
    (length : ms.length = frameStewart (i+3) n) :
    ∃ m left right cs, m.val+1 = n ∧ ms = left ++ (m,X) :: right ∧
      left.length = right.length ∧ Ordered cs n (t-2) (run (fun _ => P) left) ∧
      Exact cs P X (run (fun _ => P) left) ∧
      ∀ a ∈ cs, ∀ b ∈ cs, a.bottom < b.bottom →
        Frozen P X a.peg b.peg ms (· ∈ a.disks) (b.bottom.val+1) := by
  have enough := Global.enough (by omega) lo
  let m : Fin n := ⟨n-1,by omega⟩
  have last : m.val+1 = n := by simp only [m]; omega
  obtain ⟨board,cols,left,back,ord,ex,front,rear,eq⟩ :=
    (Shuffle.characterize (by omega) lo hi ne last).mp ⟨legal,finish,length⟩
  have opp : Exact cols X P board :=
    ⟨ex.distinct,fun Z => (ex.pegs Z).trans and_comm,ex.fibres,ex.order,ex.interval⟩
  obtain ⟨physical,real,f⟩ := clocks level lo hi ne last ord ex front
  have g := (clocks level lo hi ne.symm last ord opp rear).2.2
  refine ⟨m,left,_,cols,last,eq,?_,physical,real,?_⟩
  · rw [retrace_length,front.length ord last,rear.length ord last]
  intro a ha b hb ab
  exact fromSchedules last eq ord level front rear f g ha hb ab

end Physical

/-- One-based number of the bottom disk of each column. -/
theorem bottom (ord : Ordered cs n t c) (ex : Exact cs S T c)
    (l : List (Column n p)) (a : Column n p) (r : List (Column n p))
    (eq : cs = l ++ a :: r) :
    a.bottom.val+1 = (listed l).length + a.disks.length := by
  obtain ⟨tip,greatest,_⟩ := ord.columns a (by rw [eq]; simp)
  have pos := List.length_pos_of_mem tip
  have upper := ((ex.interval l a r eq _).mp tip).2
  have mem : (listed l).length + (a.disks.length-1) ∈ a.disks.map Fin.val := by
    rw [ex.order l a r eq,List.mem_range']
    exact ⟨a.disks.length-1,by omega,by simp⟩
  obtain ⟨d,hd,same⟩ := List.mem_map.mp mem
  have := greatest d hd
  omega

section Five

variable {P X : Fin 5} {ms : List (Move n 5)}

/-- All three pairs of auxiliary towers. Sizes and disk numbers in
the cut conditions are one-based. -/
def FiveTrace (P X : Fin 5) (ms : List (Move n 5)) (u v w : Nat) : Prop :=
  ∃ A B C : Fin 5, [A,B,C].Nodup ∧ (∀ Z, Z ∈ [A,B,C] ↔ Z ≠ P ∧ Z ≠ X) ∧
    Frozen P X A B ms (fun d => d.val < u) (u+v) ∧
    Frozen P X A C ms (fun d => d.val < u) (u+v+w) ∧
    Frozen P X B C ms (fun d => u ≤ d.val ∧ d.val < u+v) (u+v+w)

/-- Level seven, including both boundary sizes. -/
theorem five (lo : 84 ≤ n) (hi : n ≤ 120) (ne : P ≠ X)
    (legal : LegalPath (fun _ => P) ms) (finish : run (fun _ => P) ms = (fun _ => X))
    (length : ms.length = frameStewart 5 n) :
    ∃ u v w, FiveTrace P X ms u v w ∧ u+v+w = n-1 ∧
      56 ≤ u ∧ u ≤ 84 ∧ 21 ≤ v ∧ v ≤ 28 ∧ 6 ≤ w ∧ w ≤ 7 := by
  obtain ⟨m,left,right,cs,last,eq,sz,ord,ex,lock⟩ := allPairs (i := 2) (t := 7)
    (by decide) (by simpa [start] using lo) (by simpa [start] using hi) ne legal finish length
  have ix : cs.map Column.index = [2,1,0] := ord.indices
  obtain ⟨A,B,C,rfl⟩ : ∃ A B C, cs = [A,B,C] := by
    match cs with
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at ix
    | [A,B,C] => exact ⟨A,B,C,rfl⟩
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at ix
  have ha := (ord.columns A (by simp)).2.2.2
  have hb := (ord.columns B (by simp)).2.2.2
  have hc := (ord.columns C (by simp)).2.2.2
  rw [ix.1] at ha
  rw [ix.2.1] at hb
  rw [ix.2.2] at hc
  simp [start] at ha hb hc
  have count := congrArg List.length (Endpoints.ranks ord)
  have atA := bottom ord ex [] A [B,C] rfl
  have atB := bottom ord ex [A] B [C] rfl
  have atC := bottom ord ex [A,B] C [] rfl
  simp [listed] at count atA atB atC
  have first : (fun d => d ∈ A.disks) = (fun d : Fin n => d.val < A.disks.length) := by
    funext d
    apply propext
    simpa [listed] using ex.interval [] A [B,C] rfl d
  have second : (fun d => d ∈ B.disks) = (fun d : Fin n =>
      A.disks.length ≤ d.val ∧ d.val < A.disks.length+B.disks.length) := by
    funext d
    apply propext
    simpa [listed] using ex.interval [A] B [C] rfl d
  have ab := lock A (by simp) B (by simp) (by omega)
  have ac := lock A (by simp) C (by simp) (by omega)
  have bc := lock B (by simp) C (by simp) (by omega)
  rw [first,atB] at ab
  rw [first,atC] at ac
  rw [second,atC] at bc
  exact ⟨A.disks.length,B.disks.length,C.disks.length,
    ⟨A.peg,B.peg,C.peg,ex.distinct,ex.pegs,ab,ac,bc⟩,
    by omega,ha.1,ha.2,hb.1,hb.2,hc⟩

theorem five98 {ms : List (Move 98 5)} (ne : P ≠ X)
    (legal : LegalPath (fun _ => P) ms) (finish : run (fun _ => P) ms = (fun _ => X))
    (length : ms.length = frameStewart 5 98) :
    ∃ u v w, FiveTrace P X ms u v w ∧ u+v+w = 97 ∧
      62 ≤ u ∧ u ≤ 70 ∧ 21 ≤ v ∧ v ≤ 28 ∧ 6 ≤ w ∧ w ≤ 7 := by
  obtain ⟨u,v,w,h,sz,_,_,hv,hv',hw,hw'⟩ := five (by decide) (by decide) ne legal finish length
  exact ⟨u,v,w,h,sz,by omega⟩

/-- The first tower of 84 disks is immobile between the two moves of
disk 112, and the second tower of 28 between the two moves of 119. -/
theorem five120 {ms : List (Move 120 5)} (ne : P ≠ X)
    (legal : LegalPath (fun _ => P) ms) (finish : run (fun _ => P) ms = (fun _ => X))
    (length : ms.length = frameStewart 5 120) : FiveTrace P X ms 84 28 7 := by
  obtain ⟨u,v,w,h,sz,_,hu,_,hv,_,hw⟩ := five (by decide) (by decide) ne legal finish length
  rwa [show u = 84 by omega,show v = 28 by omega,show w = 7 by omega] at h

end Five

end Hanoi.Replay.Locks
