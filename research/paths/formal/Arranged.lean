module

public import Budget
public import Coverage

@[expose] public section

/-!
# Feeding the actual inner observations into the tower count

The original path supplies a star and complete intervals, the clipped path
supplies the all-active minimum. They may have different initial positions
of the inner disks. We only need agreement on the outer disks.
-/

namespace Hanoi.Replay.Arranged
open Essential Budget Propagation

set_option autoImplicit false

variable {p n u t : Nat} {S Y : Fin p} {b c : Board n p} {ms post : List (Move n p)}
  {cs : List (Column n p)}

/-- The observations create a cost window ending exactly at the end of
the projected outer path. -/
theorem observedWindow
    (s : Parity.Stage u Y c [] (Coverage.outer u ms) post)
    (legal : LegalPath b ms) (agree : ∀ i : Fin n, i.val < u → c i = b i)
    (pattern : Coverage.Pattern (Coverage.read (high u b ms)) (Coverage.Others Y)
      S (2^t-1) 0 (high u b ms).length)
    (hp : 4 ≤ p) (large : u + (p-2) ≤ n) (level : 1 ≤ t) :
    ∃ pre blocks, Coverage.outer u ms = pre ++ blocks.flatten ∧
      CostWindow u t Y c pre blocks post := by
  obtain ⟨pre, blocks, split, len, cuts, star⟩ :=
    Coverage.project_pattern (by omega) legal agree pattern
  rw [split] at s
  have stage : Parity.Stage u Y c pre blocks.flatten post := {
    legal := s.legal
    active := s.active
    optimal := s.optimal
    initial := s.initial
    outer := fun m hm => s.outer m (List.mem_append_right _ hm)
    inner := by rw [← run_append]; exact s.inner
    cover := by rw [← run_append]; exact s.cover
  }
  have count : blocks.length + 1 = 2^t := by
    rw [len, Nat.sub_add_cancel (Nat.two_pow_pos _)]
  exact ⟨pre, blocks, split, hp, large, stage, fun m hm =>
    s.outer m (List.mem_append_left _ hm), star, cuts, level, count⟩

/-- The higher-level analogue of Third.ofObserved. At the cut all outer
disks are on Y, they make no later moves, and they end on Y. -/
theorem ofObserved
    (s : Parity.Stage u Y c [] (Coverage.outer u ms) post)
    (legal : LegalPath b ms) (agree : ∀ i : Fin n, i.val < u → c i = b i)
    (pattern : Coverage.Pattern (Coverage.read (high u b ms)) (Coverage.Others Y)
      S (2^t-1) 0 (high u b ms).length)
    (hp : 4 ≤ p) (large : u + (p-2) ≤ n) (level : 1 ≤ t)
    (layout : Arrangement cs u t Y c) :
    ∀ i : Fin n, i.val < u →
      run c (Coverage.outer u ms) i = Y ∧ ¬ Visits post i ∧
      run c (Coverage.outer u ms ++ post) i = Y := by
  obtain ⟨pre, blocks, split, w⟩ := observedWindow s legal agree pattern hp large level
  intro i old
  obtain ⟨home, idle⟩ := settled w layout i old
  rw [split, run_append c (pre ++ blocks.flatten) post,
    run_stationary _ i post (fun a ha h => idle ⟨a,ha,h⟩)]
  exact ⟨home, idle, home⟩

/-- The data from one level lower. Concatenating the columns in index
order yields the consecutive initial ranks. No dynamic peg restriction
or labeling of an available peg set is required. -/
structure Ordered (cs : List (Column n p)) (u t : Nat) (c : Board n p) : Prop where
  indices : cs.map Column.index = (List.range (p-2)).reverse
  sorted : (listed cs).Pairwise (· < ·)
  ranks : ∀ i : Fin n, i ∈ listed cs ↔ i.val + 1 < u
  columns : ∀ a ∈ cs,
    a.bottom ∈ a.disks ∧ (∀ i ∈ a.disks, i ≤ a.bottom) ∧
    (∀ i ∈ a.disks, c i = a.peg) ∧
    start a.index (t+1) ≤ a.disks.length ∧ a.disks.length ≤ start a.index (t+2)

private theorem index_eq {left right : List (Column n p)} {a : Column n p}
    (indices : (left ++ a :: right).map Column.index = (List.range (p-2)).reverse) :
    a.index = right.length := by
  have reverse := congrArg List.reverse indices
  simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons,
    List.reverse_reverse, List.append_assoc, List.singleton_append] at reverse
  have len := congrArg List.length reverse
  simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map,
    List.length_range] at len
  have eq := congrArg (fun l : List Nat => l[right.length]?) reverse
  simp only [List.getElem?_append_right (by simp : (right.map Column.index).reverse.length ≤
    right.length), List.length_reverse, List.length_map, Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_range (by omega : right.length < p-2)] at eq
  exact Option.some.inj eq

/-- Repeated peg labels in the list are allowed. A peg is represented by
its first occurrence. -/
private theorem label {j : Nat} (pegs : List (Fin p)) (size : pegs.length = j+3) :
    ∃ f : Fin p → Fin (j+3), ∀ x z, x ∈ pegs → z ∈ pegs → f x = f z → x = z := by
  let f : Fin p → Fin (j+3) := fun x =>
    if h : x ∈ pegs then ⟨pegs.idxOf x, by rw [← size]; exact List.idxOf_lt_length_iff.mpr h⟩
    else ⟨0, by omega⟩
  refine ⟨f, ?_⟩
  intro x z hx hz eq
  have same : pegs.idxOf x = pegs.idxOf z := by
    simpa [f, hx, hz] using congrArg Fin.val eq
  have ax := List.idxOf_lt_length_iff.mpr hx
  have az := List.idxOf_lt_length_iff.mpr hz
  have get := congrArg pegs.get (show (⟨_, ax⟩ : Fin pegs.length) = ⟨_, az⟩ from Fin.ext same)
  exact (List.getElem_idxOf ax).symm.trans (get.trans (List.getElem_idxOf az))

/-- For a column with j - 3 columns after it, the only initial peg
labels needed are Y, the largest outer disk's peg, this column's peg
and those later pegs. This proves the static room condition. -/
theorem ordered (h : Ordered cs u t c) (room : u ≤ n) (Y : Fin p) :
    Arrangement cs u t Y c := by
  refine ⟨h.indices, ?_, h.sorted.imp Fin.ne_of_lt, h.ranks⟩
  intro a ha
  obtain ⟨bottom, greatest, init, lo, hi⟩ := h.columns a ha
  obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp ha
  have shape : listed (left ++ a :: right) =
      listed left ++ (a.disks ++ listed right) := by simp [listed]
  have asc := h.sorted
  rw [shape] at asc
  obtain ⟨_, tail, lt⟩ := List.pairwise_append.mp asc
  have order := (List.pairwise_append.mp tail).1
  have old : ∀ i ∈ a.disks, i.val < u := by
    intro i hi
    have yes : i ∈ listed (left ++ a :: right) := by
      rw [shape]
      exact List.mem_append_right _ (List.mem_append_left _ hi)
    have := (h.ranks i).mp yes
    omega
  refine ⟨order, bottom, greatest, old, init, lo, hi, ?_⟩
  let b : Fin n := ⟨u-1, by have := old a.bottom bottom; omega⟩
  let pegs := Y :: c b :: a.peg :: right.map Column.peg
  have len : pegs.length = a.index+3 := by simp [pegs, index_eq h.indices]
  obtain ⟨f, inj⟩ := label pegs len
  refine ⟨(· ∈ pegs), f, List.mem_cons_self, ?_, inj⟩
  intro i hi j ij hj
  by_cases last : j = b
  · simp [pegs, last]
  have member := (h.ranks j).mpr (by have : b.val = u-1 := rfl; omega)
  rw [shape, List.mem_append, List.mem_append] at member
  rcases member with earlier | here | later
  · have := lt j earlier i (List.mem_append_left _ hi)
    omega
  · simp [pegs, init j here]
  · obtain ⟨z, hz, jz⟩ := List.mem_flatMap.mp later
    have col := h.columns z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    have present : z.peg ∈ right.map Column.peg := List.mem_map.mpr ⟨z, hz, rfl⟩
    simp [pegs, col.2.2.1 j jz, present]

end Hanoi.Replay.Arranged
