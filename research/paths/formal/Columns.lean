module

public import Arranged

@[expose] public section

/-!
# Combining ordered columns across the two induction parameters

For a level ell, the parameter of Ordered is ell - 2. The smaller
first-tower problem is one level lower. The remaining problem is on one
fewer peg, at the same level. In either case the location of the largest
disk of the subproblem plays no role in transferring its columns.
-/

namespace Hanoi.Replay.Columns
open Budget Arranged Propagation

set_option autoImplicit false

variable {m n p q u k t : Nat}

/-- A column transported by a rank embedding and a peg relabeling. -/
def recode (rank : Fin m → Fin n) (peg : Fin q → Fin p) (a : Column m q) : Column n p :=
  ⟨peg a.peg, rank a.bottom, a.disks.map rank, a.index⟩

def embed (hu : u ≤ n) (a : Column u p) : Column n p :=
  recode (Fin.castLE hu) id a

def shift (u : Nat) (lift : Fin q → Fin (q+1)) (a : Column k q) : Column (u+k) (q+1) :=
  recode (Fin.natAdd u) lift a

private theorem listed_recode (cs : List (Column m q)) (rank : Fin m → Fin n)
    (peg : Fin q → Fin p) :
    listed (cs.map (recode rank peg)) = (listed cs).map rank := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    change (a.disks.map rank) ++ listed (cs.map (recode rank peg)) =
      (a.disks ++ listed cs).map rank
    rw [ih, List.map_append]

private theorem recode_column {cs : List (Column m q)} {c : Board m q} {b : Board n p}
    {rank : Fin m → Fin n} {peg : Fin q → Fin p}
    (h : Ordered cs m t c) (mono : ∀ i j, i ≤ j → rank i ≤ rank j)
    (agree : ∀ i : Fin m, i.val+1 < m → b (rank i) = peg (c i))
    (z : Column n p) (hz : z ∈ cs.map (recode rank peg)) :
    z.bottom ∈ z.disks ∧ (∀ i ∈ z.disks, i ≤ z.bottom) ∧
    (∀ i ∈ z.disks, b i = z.peg) ∧
    start z.index (t+1) ≤ z.disks.length ∧ z.disks.length ≤ start z.index (t+2) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  obtain ⟨hit, top, onPeg, lo, hi⟩ := h.columns a ha
  simp only [recode, List.length_map]
  refine ⟨List.mem_map.mpr ⟨_, hit, rfl⟩, ?_, ?_, lo, hi⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact mono j _ (top _ hj)
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have seen : j ∈ listed cs := List.mem_flatMap.mpr ⟨a, ha, hj⟩
    rw [agree j ((h.ranks j).mp seen), onPeg j hj]

/-- Embed the lower-level midpoint on the smallest u disks in the board
of the all-active path. The two boards need only agree below rank u-1. -/
theorem front {small : Board u p} {big : Board n p} {cs : List (Column u p)}
    (h : Ordered cs u t small) (hu : u ≤ n)
    (agree : ∀ i : Fin u, i.val+1 < u → small i = big (Fin.castLE hu i)) :
    Ordered (cs.map (embed hu)) u t big := by
  have eq : listed (cs.map (embed hu)) = (listed cs).map (Fin.castLE hu) :=
    listed_recode cs _ id
  constructor
  · rw [List.map_map]
    exact h.indices
  · rw [eq]
    exact h.sorted.map _ (fun _ _ lt => lt)
  · intro i
    rw [eq, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (h.ranks j).mp hj
    · intro lt
      let j : Fin u := ⟨i.val, by omega⟩
      exact ⟨j, (h.ranks j).mpr lt, Fin.ext rfl⟩
  · exact recode_column (rank := Fin.castLE hu) (peg := id) h (fun _ _ le => le)
      (fun i hi => (agree i hi).symm)

/-- Convert the lower-level conclusion directly to the static data
needed by the cost proof. -/
theorem layout {small : Board u p} {big : Board n p} {cs : List (Column u p)}
    (h : Ordered cs u t small) (hu : u ≤ n)
    (agree : ∀ i : Fin u, i.val+1 < u → small i = big (Fin.castLE hu i))
    (Y : Fin p) : Arrangement (cs.map (embed hu)) u t Y big :=
  ordered (front h hu agree) hu Y

theorem level_pos (j t : Nat) : 0 < start j (t+1) := by
  induction t with
  | zero => rw [(early_levels j).1]; decide
  | succ t ih => rw [next_start j (t+1)]; omega

/-- All ranks below u constitute the new first column. -/
def first (j k : Nat) (Y : Fin p) (pos : 0 < u) : Column (u+k) p :=
  ⟨Y, ⟨u-1, by omega⟩, (List.finRange u).map (Fin.castAdd k), j⟩

private theorem mem_first {j : Nat} {Y : Fin p} {pos : 0 < u} {i : Fin (u+k)} :
    i ∈ (first j k Y pos).disks ↔ i.val < u := by
  constructor
  · intro hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    exact a.isLt
  · intro hi
    exact List.mem_map.mpr ⟨⟨i.val,hi⟩, List.mem_finRange _, Fin.ext rfl⟩

private theorem sorted_first (j k : Nat) (Y : Fin p) (pos : 0 < u) :
    (first j k Y pos).disks.Pairwise (· < ·) := by
  have order : (List.finRange u).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i l hi hl il
    simpa [Fin.lt_def] using il
  exact order.map (Fin.castAdd k) (fun _ _ lt => lt)

private theorem valid_first {j : Nat} {Y : Fin p} {final : Board (u+k) p}
    (pos : 0 < u) (lo : start j (t+1) ≤ u) (hi : u ≤ start j (t+2))
    (home : ∀ i : Fin (u+k), i.val < u → final i = Y) :
    let a := first j k Y pos
    a.bottom ∈ a.disks ∧ (∀ i ∈ a.disks, i ≤ a.bottom) ∧
    (∀ i ∈ a.disks, final i = a.peg) ∧
    start a.index (t+1) ≤ a.disks.length ∧ a.disks.length ≤ start a.index (t+2) := by
  dsimp only
  refine ⟨mem_first.mpr (by simp only [first]; omega), ?_,
    fun i hi => home i (mem_first.mp hi), ?_, ?_⟩
  · intro i hi
    have := mem_first.mp hi
    change i.val ≤ u-1
    omega
  · simpa [first] using lo
  · simpa [first] using hi

/-- Prepend the settled first column to the ordered midpoint of the
remaining k disks. Only the inner positions below the final pivot
must be preserved under the peg relabeling. -/
theorem prepend {cs : List (Column k q)} {inner : Board k q} {final : Board (u+k) (q+1)}
    {Y : Fin (q+1)} (h : Ordered cs k t inner) (hq : 3 ≤ q) (more : 0 < k)
    (lo : start (q-2) (t+1) ≤ u) (hi : u ≤ start (q-2) (t+2))
    (home : ∀ i : Fin (u+k), i.val < u → final i = Y)
    (lift : Fin q → Fin (q+1))
    (agree : ∀ i : Fin k, i.val+1 < k → final (Fin.natAdd u i) = lift (inner i)) :
    Ordered (first (q-2) k Y (Nat.lt_of_lt_of_le (level_pos _ _) lo) ::
      cs.map (shift u lift)) (u+k) t final := by
  let pos := Nat.lt_of_lt_of_le (level_pos _ _) lo
  let a := first (q-2) k Y pos
  have total : listed (a :: cs.map (shift u lift)) =
      a.disks ++ (listed cs).map (Fin.natAdd u) := by
    change a.disks ++ listed (cs.map (recode (Fin.natAdd u) lift)) = _
    rw [listed_recode]
  constructor
  · rw [List.map_cons, List.map_map, show q+1-2 = q-2+1 by omega,
      List.range_succ, List.reverse_append]
    change (q-2) :: (cs.map Column.index) = _
    rw [h.indices]
    rfl
  · rw [total]
    refine List.pairwise_append.mpr ⟨sorted_first _ _ _ _,
      h.sorted.map _ (fun i j lt => by simpa [Fin.lt_def] using lt), ?_⟩
    intro i hi z hz
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    have low := mem_first.mp hi
    change i.val < u + j.val
    omega
  · intro i
    rw [total, List.mem_append, mem_first, List.mem_map]
    constructor
    · rintro (old | ⟨j, hj, rfl⟩)
      · omega
      · have := (h.ranks j).mp hj
        change u+j.val+1 < u+k
        omega
    · intro lt
      by_cases old : i.val < u
      · exact .inl old
      · let j : Fin k := ⟨i.val-u, by omega⟩
        refine .inr ⟨j, (h.ranks j).mpr (by simp only [j]; omega), Fin.ext ?_⟩
        change u+(i.val-u) = i.val
        omega
  · exact List.forall_mem_cons.mpr ⟨valid_first pos lo hi home,
      recode_column (rank := Fin.natAdd u) (peg := lift) h
        (fun i j le => by simpa [Fin.le_def] using le) agree⟩

/-- Three pegs have a single auxiliary column. -/
theorem three {final : Board n 3} {Y : Fin 3}
    (lo : start 0 (t+2) ≤ n) (hi : n ≤ start 0 (t+3))
    (home : ∀ i : Fin n, i.val+1 < n → final i = Y) :
    ∃ cs, Ordered cs n t final := by
  rw [start] at lo hi
  obtain ⟨u, rfl⟩ : ∃ u, n = u+1 := ⟨n-1, by omega⟩
  have pos : 0 < u := by omega
  let a := first 0 1 Y pos
  have eq : listed [a] = a.disks := by simp [listed]
  refine ⟨[a], rfl, ?_, ?_, ?_⟩
  · rw [eq]
    exact sorted_first _ _ _ _
  · intro i
    rw [eq, mem_first]
    omega
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact valid_first pos (by rw [start]; omega) (by rw [start]; omega)
      (fun i lt => home i (by omega))

end Hanoi.Replay.Columns
