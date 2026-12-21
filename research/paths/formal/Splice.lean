module

public import Coverage

@[expose] public section

/-!
# Joining forward and reverse pair patterns in a physical edge word

All observations use zero-based indices. An interval may end at the
word length, which itself contributes no letter. Both small half paths
use the very same pivot letter.
-/

namespace Hanoi.Replay.Splice
open Coverage

set_option autoImplicit false

variable {p k h : Nat} {l small v : Word p} {E : Edge p} {P Y : Fin p}

/-- Choose ordered physical times for the letters of a subsequence. -/
private theorem embed {x y : Word p} (sub : x.Sublist y) :
    ∃ f : Nat → Nat, (∀ i j, i ≤ j → f i ≤ f j) ∧
      (∀ i, f i ≤ y.length) ∧ ∀ t e, read x t e → read y (f t) e := by
  induction sub with
  | slnil =>
    exact ⟨fun _ => 0, fun _ _ _ => Nat.le_refl _, fun _ => Nat.zero_le _, fun _ _ hit =>
      by simp [Coverage.read] at hit⟩
  | cons a _ ih =>
    obtain ⟨f, mono, le, keep⟩ := ih
    refine ⟨fun i => f i + 1, fun i j h => Nat.succ_le_succ (mono i j h),
      fun i => Nat.succ_le_succ (le i), ?_⟩
    intro t e hit
    exact keep t e hit
  | cons_cons a _ ih =>
    obtain ⟨f, mono, le, keep⟩ := ih
    let g : Nat → Nat := fun i => match i with
      | 0 => 0
      | n+1 => f n + 1
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i j ij
      cases i with
      | zero => exact Nat.zero_le _
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact Nat.succ_le_succ (mono i j (by omega))
    · intro i
      cases i with
      | zero => exact Nat.zero_le _
      | succ i => exact Nat.succ_le_succ (le i)
    · intro i e hit
      cases i with
      | zero => exact hit
      | succ i => exact keep i e hit

private theorem leftMap (l v : Word p) (E : Edge p) (t : Nat) (e : Edge p)
    (hit : read (l ++ [E]) t e) :
    read (l ++ E :: v) (min t l.length) e := by
  unfold Coverage.read at hit ⊢
  by_cases early : t < l.length
  · rw [List.getElem?_append_left early] at hit
    rwa [Nat.min_eq_left (Nat.le_of_lt early), List.getElem?_append_left early]
  · have late := Nat.le_of_not_gt early
    rw [List.getElem?_append_right late, List.getElem?_singleton] at hit
    split at hit
    · simpa [Nat.min_eq_right late, List.getElem?_append_right] using hit
    · contradiction

/-- The final pivot of the reverse half and its formal right endpoint
are both sent to the original pivot. Earlier reverse letters are sent
into the chosen part of the suffix in reverse order. -/
private theorem rightMap (l : Word p) (E : Edge p)
    (sub : small.Sublist (v.take h)) :
    ∃ f : Nat → Nat, (∀ i j, i ≤ j → f j ≤ f i) ∧
      (∀ t e, read (small.reverse ++ [E]) t e → read (l ++ E :: v) (f t) e) ∧
      f (small.length+1) = l.length ∧ f 0 ≤ l.length+1+h := by
  obtain ⟨g, mono, cap, letters⟩ := embed sub
  let f := fun i => if i < small.length then
      l.length + 1 + g (small.length - 1 - i) else l.length
  refine ⟨f, ?_, ?_, by unfold f; split <;> omega, ?_⟩
  · intro i j ij
    have le := mono (small.length - 1 - j) (small.length - 1 - i) (by omega)
    unfold f
    (repeat' split) <;> omega
  · intro t e hit
    unfold Coverage.read at hit ⊢
    unfold f
    split
    next early =>
      rw [List.getElem?_append_left (by simpa using early), List.getElem?_reverse early] at hit
      have seen := letters _ _ hit
      unfold Coverage.read at seen
      rw [List.getElem?_take] at seen
      rw [List.getElem?_append_right (by omega),
        show l.length + 1 + g (small.length - 1 - t) - l.length =
          g (small.length - 1 - t) + 1 by omega, List.getElem?_cons_succ]
      split at seen
      · exact seen
      · contradiction
    next late =>
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_singleton] at hit
      split at hit
      · simpa [List.getElem?_append_right] using hit
      · contradiction
  · have bound := cap (small.length - 1 - 0)
    rw [List.length_take] at bound
    unfold f
    split <;> omega

/-- Combine the two half patterns and the coverage on the remaining
pegs. The last statement is retained for use in the next induction step. -/
theorem joined
    (left : Pattern (read (l ++ [edge P Y])) (fun _ => True) P k 0 (l.length+1))
    (right : Pattern (read (small.reverse ++ [edge P Y])) (fun _ => True)
      Y k 0 (small.length+1))
    (sub : small.Sublist (v.take h)) (bound : h ≤ v.length)
    (rest : Full (read (l ++ edge P Y :: v)) (Others Y)
      (if k = 0 then l.length else l.length+1+h) (l ++ edge P Y :: v).length) :
    Pattern (read (l ++ edge P Y :: v)) (fun _ => True) P (2*k+1) 0
      (l ++ edge P Y :: v).length ∧
    Full (read (l ++ edge P Y :: v)) (fun _ => True)
      l.length (l ++ edge P Y :: v).length := by
  have head := map_pattern (fun i => min i l.length)
    (fun i j le => by omega) (leftMap l v (edge P Y)) left
  rw [Nat.min_eq_left (Nat.zero_le _), Nat.min_eq_right (by omega)] at head
  obtain ⟨f, anti, letters, pivot, before⟩ := rightMap l (edge P Y) sub
  have final : f 0 ≤ (l ++ edge P Y :: v).length := by
    simp only [List.length_append, List.length_cons]
    omega
  constructor
  · apply Coverage.splice head right f anti letters pivot final
    intro x z hx hz ne
    obtain ⟨t, low, high, seen⟩ := rest x z hx.2 hz.2 ne
    refine ⟨t, ?_, high, seen⟩
    split <;> split at low <;> omega
  · obtain ⟨a, _, back, chain⟩ := right
    apply add_star (y := Y)
    · intro z _ ne
      obtain ⟨t, start, stop, seen⟩ := back z trivial ne
      have lower := anti t (small.length+1) (Nat.le_trans stop chain.le)
      rw [pivot] at lower
      exact ⟨f t, lower, Nat.le_trans (anti _ _ start) final, letters t _ seen⟩
    · intro x z hx hz ne
      obtain ⟨t, low, high, seen⟩ := rest x z hx.2 hz.2 ne
      exact ⟨t, by split at low <;> omega, high, seen⟩

end Hanoi.Replay.Splice
