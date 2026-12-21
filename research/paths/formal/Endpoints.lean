module
public import Base

@[expose] public section

/-!
# The actual auxiliary towers at the last cut

Tight half paths use every auxiliary peg immediately before the largest
disk moves, even before any consecutive-column conclusion is available.
With the ordered column list this identifies every complete fibre of
the board, including the endpoints of its rank interval.
-/

namespace Hanoi.Replay.Endpoints
open Essential Budget Propagation FirstSplit Metric Arranged

set_option autoImplicit false

variable {n p i t j : Nat} {P X : Fin (i+3)} {m : Fin n}
  {xs : List (Move n (i+3))}

private theorem enough (i t : Nat) (level : 2 ≤ t) : i+2 ≤ start i t := by
  induction level with
  | refl => simp only [Base.startTwo, Nat.le_refl]
  | step _ ih => rw [next_start]; exact Nat.le_trans ih (Nat.le_add_right ..)

/-- Each auxiliary peg holds a disk at the last cut of any tight half
in level two or higher. The first cut fixes a witness for its own peg,
and the upper projection supplies witnesses for all the other pegs. -/
theorem occupied (h : Half i P X m xs)
    (lo : start i (t+1) ≤ n) (hi : n ≤ start i (t+2)) (level : 1 ≤ t)
    (Z : Fin (i+3)) (zp : Z ≠ P) (zx : Z ≠ X) :
    ∃ d < m, run (fun _ => P) xs d = Z := by
  have large := Nat.le_trans (enough i (t+1) (by omega)) lo
  have last := h.last
  induction i generalizing n with
  | zero =>
    let d : Fin n := ⟨0, by omega⟩
    have lt : d < m := by simp only [d, Fin.lt_def]; omega
    have clr := h.clear d lt
    have source := run_stationary (fun _ => P) m xs
      (fun a ha eq => h.idle ⟨a,ha,eq⟩)
    have px : P ≠ X := fun e => ((legalPath_append ..).mp h.legal).2.1.1 (source.trans e)
    exact ⟨d,lt,by omega⟩
  | succ i ih =>
    obtain ⟨d,Y,pre,tail,cut⟩ := h.firstCut (by omega)
    by_cases eq : Z = Y
    · subst Z
      refine ⟨d,cut.below,?_⟩
      rw [cut.eq, run_append, run, run_stationary _ d tail
        (fun a ha e => cut.idle ⟨a,ha,e⟩)]
      simp [place]
    obtain ⟨r,size⟩ : ∃ r : Nat, r = d.val+1 := ⟨_,rfl⟩
    obtain ⟨k,nk⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
    subst n
    obtain ⟨b,ys,inner⟩ := cut.upperHalf h size
    obtain ⟨_,_,small,big⟩ := cut.cells lo hi
    rw [← size, Nat.add_sub_cancel_left] at small big
    have avoid {A : Fin (i+4)} (za : Z ≠ A) (ay : A ≠ Y) : omitPeg Y Z ≠ omitPeg Y A := by
      intro e
      have same := congrArg (liftPeg Y) e
      rw [lift_omit _ _ eq, lift_omit _ _ ay] at same
      exact za same
    obtain ⟨l,lt,home⟩ := ih inner.half small big (omitPeg Y Z)
      (avoid zp cut.source.symm) (avoid zx cut.target.symm)
      (Nat.le_trans (enough i _ (by omega)) small) inner.half.last
    exact ⟨Fin.natAdd r l, by rw [← inner.index]; change r + l.val < r + b.val; omega, by
      rw [inner.finish, home, lift_omit _ _ eq]⟩

/-- A sharp cover of a list of distinct values has no repetitions. -/
private theorem perm_of_cover {α : Type} {l r : List α} (uniq : l.Nodup)
    (sub : l ⊆ r) (len : r.length ≤ l.length) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    have : r = [] := by simpa using len
    simp [this]
  | cons a as ih =>
    obtain ⟨left,right,rfl⟩ := List.mem_iff_append.mp (sub List.mem_cons_self)
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp uniq
    apply List.Perm.trans _ List.perm_middle.symm
    apply List.Perm.cons
    refine ih nd ?_ (by simp only [List.length_cons, List.length_append] at len ⊢; omega)
    intro b hb
    have yes := sub (List.mem_cons_of_mem a hb)
    rw [List.mem_append, List.mem_cons] at yes
    exact List.mem_append.mpr (yes.imp_right (fun h => h.resolve_left (by
      rintro rfl
      contradiction)))

variable {cs : List (Column n p)} {c : Board n p}

/-- There are no gaps or repetitions in the concatenation. -/
theorem ranks (ord : Ordered cs n j c) :
    (listed cs).map Fin.val = List.range (n-1) := by
  have asc : ((listed cs).map Fin.val).Pairwise (· < ·) :=
    List.Pairwise.map _ (fun _ _ lt => lt) ord.sorted
  have mem : ∀ x, x ∈ (listed cs).map Fin.val ↔ x ∈ List.range (n-1) := by
    intro x
    rw [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨d,hd,rfl⟩
      have := (ord.ranks d).mp hd
      omega
    · intro hx
      exact ⟨⟨x,by omega⟩, (ord.ranks _).mpr (by simp; omega), rfl⟩
  have nd : ((listed cs).map Fin.val).Nodup := asc.imp Nat.ne_of_lt
  have len := nd.length_le_of_subset (l₂ := List.range (n-1)) (fun {x} => (mem x).mp)
  have perm := perm_of_cover List.nodup_range (fun {x} => (mem x).mpr) len
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ _ _ => by omega) asc List.pairwise_lt_range
    perm.symm

/-- The length of the preceding columns gives the exact rank offset. -/
theorem slice {left right : List (Column n p)} {a : Column n p}
    (ord : Ordered (left ++ a :: right) n j c) :
    a.disks.map Fin.val = List.range' (listed left).length a.disks.length := by
  have eq := ranks ord
  have shape : listed (left ++ a :: right) = listed left ++ (a.disks ++ listed right) :=
    by simp [listed]
  rw [shape, List.map_append, List.map_append] at eq
  refine List.ext_getElem (by simp) ?_
  intro q hq _
  let k := (listed left).length + q
  have fit : k < (List.range (n-1)).length := by
    rw [← eq]
    simp only [List.length_append, List.length_map, k] at hq ⊢
    omega
  have val := List.getElem_range fit
  simp only [← eq] at val
  rw [List.getElem_append_right (by simp [k])] at val
  simp only [List.length_map, k, Nat.add_sub_cancel_left] at val
  rw [List.getElem_append_left hq] at val
  rw [List.getElem_range', Nat.one_mul]
  exact val

/-- Peg labels and full rank intervals of a physical endpoint. -/
structure Exact (cs : List (Column n p)) (P X : Fin p) (c : Board n p) : Prop where
  distinct : (cs.map Column.peg).Nodup
  pegs : ∀ Z, Z ∈ cs.map Column.peg ↔ Z ≠ P ∧ Z ≠ X
  fibres : ∀ a ∈ cs, ∀ d, d ∈ a.disks ↔ c d = a.peg
  order : ∀ left a right, cs = left ++ a :: right →
    a.disks.map Fin.val = List.range' (listed left).length a.disks.length
  interval : ∀ left a right, cs = left ++ a :: right → ∀ d : Fin n,
    d ∈ a.disks ↔ (listed left).length ≤ d.val ∧ d.val < (listed left).length + a.disks.length

private theorem equal_columns {a b : Column n p} (nd : (cs.map Column.peg).Nodup)
    (ha : a ∈ cs) (hb : b ∈ cs) (same : a.peg = b.peg) : a = b := by
  obtain ⟨x,hx,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_iff_getElem.mp hb
  have eq : x = y := by
    apply nd.eq_of_getElem_eq (by simpa using hx) (by simpa using hy)
    simpa only [List.getElem_map] using same
  subst y
  rfl

/-- A sharp cover by the given number of columns simultaneously
identifies all labels and all disks in each labelled column. -/
theorem exactColumns {cs : List (Column n (i+3))} (h : MetricHalf i P X m xs)
    (lo : start i t ≤ n) (hi : n ≤ start i (t+1)) (level : 3 ≤ t)
    (ord : Ordered cs n j (run (fun _ => P) xs)) :
    Exact cs P X (run (fun _ => P) xs) := by
  have large := Nat.le_trans (enough i t (by omega)) lo
  have half := ofShortest h.last h.idle h.legal large h.value
  have last := h.last
  have pegs : ∀ Z, Z ∈ cs.map Column.peg ↔ Z ≠ P ∧ Z ≠ X := by
    intro Z
    rw [List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨bottom,_,same,_⟩ := ord.columns a ha
      have rank := (ord.ranks a.bottom).mp (List.mem_flatMap.mpr ⟨a,ha,bottom⟩)
      rw [← same a.bottom bottom]
      exact half.clear _ (by omega)
    · rintro ⟨zp,zx⟩
      obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
      obtain ⟨d,lt,e⟩ := occupied half lo hi (by omega) Z zp zx
      obtain ⟨a,ha,hd⟩ := List.mem_flatMap.mp ((ord.ranks d).mpr (by omega))
      exact ⟨a,ha,((ord.columns a ha).2.2.1 _ hd).symm.trans e⟩
  have cover : List.finRange (i+3) ⊆ P :: X :: cs.map Column.peg := by
    intro Z _
    by_cases zp : Z = P
    · simp [zp]
    by_cases zx : Z = X
    · simp [zx]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((pegs Z).mpr ⟨zp,zx⟩))
  have len := congrArg List.length ord.indices
  simp only [List.length_reverse, List.length_map, List.length_range] at len
  have perm := perm_of_cover (List.nodup_finRange _) cover (by simp; omega)
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp
    (perm.nodup (List.nodup_finRange _))).2).2
  refine ⟨nd,pegs,?_,?_,?_⟩
  · intro a ha d
    refine ⟨(ord.columns a ha).2.2.1 d, ?_⟩
    intro e
    have off := ((pegs a.peg).mp (List.mem_map_of_mem ha)).1
    have ne : d ≠ m := by
      rintro rfl
      exact off (e.symm.trans h.source)
    obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp ((ord.ranks d).mpr (by omega))
    rw [equal_columns nd ha hb (e.symm.trans ((ord.columns b hb).2.2.1 _ hd))]
    exact hd
  · rintro left a right rfl
    exact slice ord
  · rintro left a right rfl d
    have mem : d ∈ a.disks ↔ d.val ∈ a.disks.map Fin.val := by
      refine ⟨fun hd => List.mem_map_of_mem hd, ?_⟩
      intro hd
      obtain ⟨e,he,eq⟩ := List.mem_map.mp hd
      exact Fin.ext eq ▸ he
    rw [mem, slice ord, List.mem_range']
    simp only [Nat.one_mul]
    constructor
    · rintro ⟨q,hq,eq⟩
      omega
    · rintro ⟨_,_⟩
      exact ⟨d.val - (listed left).length, by omega, by omega⟩

end Hanoi.Replay.Endpoints
