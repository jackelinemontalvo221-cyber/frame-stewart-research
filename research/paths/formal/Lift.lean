module

public import Bridge
public import FirstSplit

@[expose] public section

/-!
# Lifting witnesses and pair observations through a deleted peg

The inner path comes with a disk-index-preserving projection and a word
identity. This file uses just that identity, so the available actions
and the observation times stay in their original order.
-/

namespace Hanoi.Replay.Lift
open FirstSplit Bridge Coverage

set_option autoImplicit false

variable {p i r k a b count : Nat}

private theorem avoids {Y : Fin (p+2)} (W : Word (p+1)) :
    Avoids Y (W.map (renameEdge (liftPeg Y))) := by
  intro e he
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
  unfold renameEdge edge
  split <;> exact ⟨lift_off _ _, lift_off _ _⟩

private theorem uses {Y X : Fin (p+2)} {W : Word (p+1)}
    (off : X ≠ Y) (h : ¬ Avoids (omitPeg Y X) W) :
    ¬ Avoids X (W.map (renameEdge (liftPeg Y))) := by
  intro missed
  apply h
  intro e he
  have clear := missed _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  have ne (j : Fin (p+1)) (free : liftPeg Y j ≠ X) : j ≠ omitPeg Y X :=
    fun eq => free ((congrArg (liftPeg Y) eq).trans (lift_omit Y X off))
  unfold renameEdge edge at clear
  split at clear <;> simp only at clear
  · exact ⟨ne _ clear.1, ne _ clear.2⟩
  · exact ⟨ne _ clear.2, ne _ clear.1⟩

/-- The full cost inequality and the unused prefix are preserved. -/
theorem activeMap {W V : Word (p+1)} (Y : Fin (p+2))
    (h : Active i k (fun _ => True) W a V) :
    Active i k (Others Y) (W.map (renameEdge (liftPeg Y))) a
      (V.map (renameEdge (liftPeg Y))) ∧ Avoids Y (V.map (renameEdge (liftPeg Y))) := by
  refine ⟨⟨h.play.map (liftPeg Y) (fun _ _ eq => lift_inj Y eq), ?_, ?_, ?_⟩, avoids V⟩
  · rw [← List.map_drop]
    exact h.sub.map _
  · exact fun X off => uses off (h.cover _ trivial)
  · simpa only [List.length_map] using h.price

private theorem saw {Y : Fin (p+2)} {W : Word (p+1)} {P X : Fin (p+2)}
    (hp : P ≠ Y) (hx : X ≠ Y)
    (h : Saw (read W) a b (omitPeg Y P) (omitPeg Y X)) :
    Saw (read (W.map (renameEdge (liftPeg Y)))) a b P X := by
  obtain ⟨j, lo, hi, hit⟩ := h
  refine ⟨j, lo, hi, ?_⟩
  unfold Coverage.read at hit ⊢
  rw [List.getElem?_map, hit, Option.map_some, rename_edge, lift_omit Y P hp, lift_omit Y X hx]

private theorem chain {Y : Fin (p+2)} {W : Word (p+1)}
    (h : Chain (read W) (fun _ => True) count a b) :
    Chain (read (W.map (renameEdge (liftPeg Y)))) (Others Y) count a b := by
  induction h with
  | nil => exact .nil _
  | step le full _ ih =>
    refine .step le ?_ ih
    intro X Z x z ne
    exact saw x z (full _ _ trivial trivial (fun eq => ne (omit_inj x z eq)))

/-- Reading the same indexed letters after putting back Y. -/
theorem patternMap {P Y : Fin (p+2)} {W : Word (p+1)} (hp : P ≠ Y)
    (h : Pattern (read W) (fun _ => True) (omitPeg Y P) count a b) :
    Pattern (read (W.map (renameEdge (liftPeg Y)))) (Others Y) P count a b := by
  obtain ⟨t, le, star, blocks⟩ := h
  refine ⟨t, le, ?_, chain blocks⟩
  intro X x ne
  exact saw hp x (star _ trivial (fun eq => ne (omit_inj hp x eq)))

variable {P X Y : Fin (i+4)} {m : Fin (r+k)} {j : Fin k}
  {xs : List (Move (r+k) (i+4))} {ys : List (Move k (i+3))}

/-- The active inner witness lifted to the high letters of the full path. -/
theorem active (inner : Inner i r P X Y m j xs ys)
    {V : Word (i+3)}
    (h : Active i k (fun _ => True)
      (word (fun _ => omitPeg Y P) (ys ++ [(j,omitPeg Y X)])) a V) :
    ∃ U, Active i k (Others Y) (high r (fun _ => P) (xs ++ [(m,X)])) a U ∧
      Avoids Y U := by
  rw [← inner.fullWord]
  exact ⟨_, activeMap Y h⟩

/-- Lift a prefix ending at the first inner group bottom, including
that move, with the same number of complete intervals. -/
theorem pattern (inner : Inner i r P X Y m j xs ys) (hp : P ≠ Y)
    (h : Pattern (read ((word (fun _ => omitPeg Y P)
      (ys ++ [(j,omitPeg Y X)])).take (a+1))) (fun _ => True) (omitPeg Y P)
      count 0 (a+1)) :
    Pattern (read ((high r (fun _ => P) (xs ++ [(m,X)])).take (a+1)))
      (Others Y) P count 0 (a+1) := by
  rw [← inner.fullWord, ← List.map_take]
  exact patternMap hp h

/-- A complete interval ending at the right endpoint of the inner
word lifts without changing its left endpoint. -/
theorem fullEnd (inner : Inner i r P X Y m j xs ys)
    (h : Full (read (word (fun _ => omitPeg Y P) (ys ++ [(j,omitPeg Y X)])))
      (fun _ => True) a
      (word (fun _ => omitPeg Y P) (ys ++ [(j,omitPeg Y X)])).length) :
    Full (read (high r (fun _ => P) (xs ++ [(m,X)]))) (Others Y)
      a (high r (fun _ => P) (xs ++ [(m,X)])).length := by
  rw [← inner.fullWord, List.length_map]
  intro U Z hu hz ne
  exact saw hu hz (h _ _ trivial trivial (fun eq => ne (omit_inj hu hz eq)))

end Hanoi.Replay.Lift
