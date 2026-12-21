module

public import Halves
public import Splice

@[expose] public section

/-!
# The terminal interval of the first transfer

All observed edges are read at their original indices. The word of the
small return trip is read in forward order when it is embedded into the
actual suffix. The first large pivot supplies the lower endpoint for the
remaining full interval.
-/

namespace Hanoi.Replay.Terms
open Essential Metric Halves FirstSplit Coverage

set_option autoImplicit false

variable {n p i t : Nat}

/-- Let the last part of a word contain all required pairs. It still
does so when extra edges are inserted in that part, independently of
how long the preceding word has become. -/
private theorem full_tail {U V W Z : Word p} {S : Pegs p}
    (full : Full (Coverage.read (U ++ V)) S U.length (U ++ V).length)
    (sub : V.Sublist Z) :
    Full (Coverage.read (W ++ Z)) S W.length (W ++ Z).length := by
  intro x y hx hy ne
  obtain ⟨j, lo, _, letter⟩ := full x y hx hy ne
  unfold Coverage.read at letter
  rw [List.getElem?_append_right lo] at letter
  have mem := sub.subset (List.mem_of_getElem? letter)
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp mem
  refine ⟨W.length + k.val, Nat.le_add_right .., ?_, ?_⟩
  · rw [List.length_append]
    omega
  · unfold Coverage.read
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    exact List.getElem?_eq_some_iff.mpr ⟨k.isLt, hk⟩

private theorem old_sub {u : Nat} {c : Board n p} {zs : List (Move n p)}
    (room : u ≤ n) (legal : LegalPath c zs) :
    (word c (Coverage.outer u zs)).Sublist (word c zs) := by
  obtain ⟨_, _, eq, sub⟩ := Metric.project room (b := c ∘ Fin.castLE room)
    (fun _ => rfl) legal
  exact eq ▸ sub

variable {P X Y : Fin (i+4)} {m d : Fin n}
  {xs pre tail A B : List (Move n (i+4))} {a : Move n (i+4)}
  {back : List (Move (d.val+1) (i+4))}

private theorem origin (cut : Cut i P X Y m d xs pre tail) : run (fun _ => P) pre d = P :=
  run_stationary _ _ _ (fun m hm => Fin.ne_of_lt (cut.early m hm))

/-- The indexed inner suffix lifts to the original suffix starting at
the same physical move a. -/
theorem full_suffix (cut : Cut i P X Y m d xs pre tail)
    (split : (d,Y) :: (tail ++ [(m,X)]) = A ++ a :: B)
    (full : Full (Coverage.read (high (d.val+1) (fun _ => P) (xs ++ [(m,X)]))) (Others Y)
      (high (d.val+1) (run (fun _ => P) pre) A).length
      (high (d.val+1) (fun _ => P) (xs ++ [(m,X)])).length) :
    let s := run (fun _ => P) pre
    let l := word (fun _ => P) pre
    let v := word (place s d Y) (tail ++ [(m,X)])
    Full (Coverage.read (l ++ edge P Y :: v)) (Others Y)
      (l.length + A.length) (l ++ edge P Y :: v).length := by
  let s := run (fun _ => P) pre
  let l := word (fun _ => P) pre
  let v := word (place s d Y) (tail ++ [(m,X)])
  have empty : high (d.val+1) (fun _ => P) pre = [] := by
    apply high_idle
    rintro j high ⟨z, hz, eq⟩
    have := cut.early z hz
    omega
  have expansion : high (d.val+1) (fun _ => P) (xs ++ [(m,X)]) =
      high (d.val+1) s A ++ high (d.val+1) (run s A) (a :: B) := by
    rw [cut.eq, List.append_assoc, List.cons_append, split, high_append, empty,
      List.nil_append, high_append]
  rw [expansion] at full
  have transfer := full_tail (W := l ++ word s A) full (high_sub _ _ _)
  have letters : l ++ edge P Y :: v = (l ++ word s A) ++ word (run s A) (a :: B) := by
    rw [List.append_assoc, ← word_append, ← split, word]
    change l ++ edge P Y :: v = l ++ edge (s d) Y :: v
    rw [show s d = P from origin cut]
  rw [← letters, List.length_append, length_word s] at transfer
  exact transfer

/-- At the lowest level under consideration the entire suffix is
available. Higher up, the outer disks have stopped by the indicated
inner pivot, so the mapped return letters already lie before it. -/
theorem tails (legal : LegalPath (fun _ => P) (xs ++ [(m,X)]))
    (cut : Cut i P X Y m d xs pre tail) (reverse : Reflected P Y d pre tail back)
    (split : (d,Y) :: (tail ++ [(m,X)]) = A ++ a :: B) (large : d.val+1 ≤ a.1.val)
    (stopped : t = 3 ∨ ∀ j : Fin n, j.val < d.val+1 → ¬ Visits (a :: B) j)
    (full : Full (Coverage.read (high (d.val+1) (fun _ => P) (xs ++ [(m,X)]))) (Others Y)
      (high (d.val+1) (run (fun _ => P) pre) A).length
      (high (d.val+1) (fun _ => P) (xs ++ [(m,X)])).length) :
    let s := run (fun _ => P) pre
    let l := word (fun _ => P) pre
    let v := word (place s d Y) (tail ++ [(m,X)])
    let small := (word (fun _ => Y) back).reverse
    ∃ h, h ≤ v.length ∧ small.Sublist (v.take h) ∧
      Full (Coverage.read (l ++ edge P Y :: v)) (Others Y)
        (if 2^(t-3)-1 = 0 then l.length else l.length+1+h)
        (l ++ edge P Y :: v).length := by
  let s := run (fun _ => P) pre
  let l := word (fun _ => P) pre
  let v := word (place s d Y) (tail ++ [(m,X)])
  let small := (word (fun _ => Y) back).reverse
  have rest := full_suffix cut split full
  rw [cut.eq, List.append_assoc, List.cons_append] at legal
  have ok : LegalPath (place s d Y) (tail ++ [(m,X)]) :=
    ((legalPath_append ..).mp legal).2.2
  have no : ¬ m.val < d.val+1 := by have := cut.below; omega
  have path : small = word (place s d Y) (Coverage.outer (d.val+1) (tail ++ [(m,X)])) := by
    unfold small
    rw [reverse.letters, List.reverse_reverse]
    simp [Coverage.outer, no, s]
  by_cases zero : 2^(t-3)-1 = 0
  · refine ⟨v.length, Nat.le_refl _, ?_, ?_⟩
    · change small.Sublist (v.take v.length)
      rw [path, List.take_length]
      exact old_sub d.isLt ok
    · rw [ite_eq_left zero]
      intro x z hx hz xz
      obtain ⟨j, lo, hi, seen⟩ := rest x z hx hz xz
      exact ⟨j, Nat.le_trans (Nat.le_add_right ..) lo, hi, seen⟩
  have fixed := stopped.resolve_left (fun eq => zero (by simp [eq]))
  have empty : Coverage.outer (d.val+1) (a :: B) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj low
    exact fixed j.1 (of_decide_eq_true low) ⟨j, hj, rfl⟩
  obtain ⟨C, rfl, heads⟩ : ∃ C, A = (d,Y) :: C ∧ tail ++ [(m,X)] = C ++ a :: B := by
    cases A with
    | nil =>
      have first := (List.cons.inj split).1
      subst a
      simp at large
      omega
    | cons b C =>
      obtain ⟨rfl, eq⟩ := List.cons.inj split
      exact ⟨C, rfl, eq⟩
  have value : v = word (place s d Y) C ++ word (run (place s d Y) C) (a :: B) := by
    unfold v
    rw [heads, word_append]
  rw [heads] at ok path
  refine ⟨C.length, ?_, ?_, ?_⟩
  · change C.length ≤ v.length
    rw [value, List.length_append, length_word]
    omega
  · change small.Sublist (v.take C.length)
    have select : Coverage.outer (d.val+1) (C ++ a :: B) = Coverage.outer (d.val+1) C := by
      rw [show Coverage.outer (d.val+1) (C ++ a :: B) =
        Coverage.outer (d.val+1) C ++ Coverage.outer (d.val+1) (a :: B) by simp [Coverage.outer],
        empty, List.append_nil]
    rw [path, select, value, ← length_word (place s d Y) C, List.take_left]
    exact old_sub d.isLt ((legalPath_append ..).mp ok).1
  · rw [ite_eq_right zero, show l.length + 1 + C.length =
        l.length + ((d,Y) :: C).length by simp; omega]
    exact rest

/-- Combine the two lower-level patterns and the terminal interval of
the remaining groups. The second result retains the precise start of
the final complete interval for the next larger peg count. -/
theorem parent (level : 3 ≤ t) (legal : LegalPath (fun _ => P) (xs ++ [(m,X)]))
    (cut : Cut i P X Y m d xs pre tail) (reverse : Reflected P Y d pre tail back)
    (split : (d,Y) :: (tail ++ [(m,X)]) = A ++ a :: B) (large : d.val+1 ≤ a.1.val)
    (stopped : t = 3 ∨ ∀ j : Fin n, j.val < d.val+1 → ¬ Visits (a :: B) j)
    (full : Full (Coverage.read (high (d.val+1) (fun _ => P) (xs ++ [(m,X)]))) (Others Y)
      (high (d.val+1) (run (fun _ => P) pre) A).length
      (high (d.val+1) (fun _ => P) (xs ++ [(m,X)])).length)
    (left : let W := word (fun _ => P) (trim (d.val+1) pre ++ [(Fin.last d.val,Y)])
      Pattern (Coverage.read W) (fun _ => True) P (2^(t-3)-1) 0 W.length)
    (right : let W := word (fun _ => Y) (back ++ [(Fin.last d.val,P)])
      Pattern (Coverage.read W) (fun _ => True) Y (2^(t-3)-1) 0 W.length) :
    let W := word (fun _ => P) (xs ++ [(m,X)])
    Pattern (Coverage.read W) (fun _ => True) P (2^(t-2)-1) 0 W.length ∧
    Full (Coverage.read W) (fun _ => True) pre.length W.length := by
  let s := run (fun _ => P) pre
  let l := word (fun _ => P) pre
  let v := word (place s d Y) (tail ++ [(m,X)])
  let small := (word (fun _ => Y) back).reverse
  obtain ⟨h, bound, sub, rest⟩ := tails (t := t) legal cut reverse split large stopped full
  have head : word (fun _ => P) (trim (d.val+1) pre ++ [(Fin.last d.val,Y)]) =
      l ++ [edge P Y] := by
    have eq := (firstHalf ((legalPath_append ..).mp legal).1 cut).2.2.2
    rw [eq, word_append, word, origin cut]
    rfl
  have endWord : word (fun _ => Y) (back ++ [(Fin.last d.val,P)]) =
      small.reverse ++ [edge P Y] := by
    unfold small
    rw [List.reverse_reverse, word_append, word, reverse.half.source, edge_symm Y P]
    rfl
  have whole : word (fun _ => P) (xs ++ [(m,X)]) = l ++ edge P Y :: v := by
    rw [cut.eq, List.append_assoc, List.cons_append, word_append, word]
    change l ++ edge (s d) Y :: v = _
    rw [show s d = P from origin cut]
  dsimp only at left right ⊢
  rw [head, List.length_append, List.length_singleton] at left
  rw [endWord, List.length_append, List.length_singleton, List.length_reverse] at right
  have joined := Splice.joined left right sub bound rest
  have len : l.length = pre.length := length_word _ _
  rw [whole, ← Coverage.number level, ← len]
  exact joined

end Hanoi.Replay.Terms
