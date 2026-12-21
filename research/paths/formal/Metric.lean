module

public import Coverage
public import HanoiAllExact

@[expose] public section

/-!
# Shortest half paths on the actual disk sets

A half path starts at a perfect tower. The move list xs excludes the
pivot move. All length formulas count that move exactly once.
-/

namespace Hanoi.Replay.Metric
open Essential Propagation

set_option autoImplicit false

variable {n p i : Nat}

/-- A shortest half path ending with the largest disk moving from P to X.
The quantity distance i n is the exact transfer length on i + 3 pegs. -/
structure MetricHalf (i : Nat) (P X : Fin (i+3)) (m : Fin n)
    (xs : List (Move n (i+3))) : Prop where
  last : m.val + 1 = n
  idle : ¬ Visits xs m
  legal : LegalPath (fun _ => P) (xs ++ [(m,X)])
  cost : distance i n = 2*xs.length + 1

variable {P X : Fin (i+3)} {m : Fin n} {xs : List (Move n (i+3))}

theorem MetricHalf.value (h : MetricHalf i P X m xs) :
    frameStewart (i+3) n = 2*xs.length + 1 := by
  rw [← frameStewart_distance, h.cost]

theorem MetricHalf.source (h : MetricHalf i P X m xs) :
    run (fun _ => P) xs m = P :=
  run_stationary _ m xs (fun a ha eq => h.idle ⟨a, ha, eq⟩)

theorem MetricHalf.ne (h : MetricHalf i P X m xs) : P ≠ X := by
  have pivot := ((legalPath_append ..).mp h.legal).2.1
  exact fun eq => pivot.1 (h.source.trans eq)

/-- Project moves to the first u ranks, keeping their actual destinations
and changing the disk type to Fin u. -/
def trim (u : Nat) (zs : List (Move n p)) : List (Move u p) :=
  zs.filterMap (fun a => if h : a.1.val < u then some (⟨a.1.val,h⟩, a.2) else none)

variable {u : Nat} {c : Board n p} {b : Board u p} {zs : List (Move n p)}

theorem trim_append (u : Nat) (vs zs : List (Move n p)) :
    trim u (vs ++ zs) = trim u vs ++ trim u zs := by simp [trim]

theorem trim_keep {a : Move n p} (h : a.1.val < u) :
    trim u (a :: zs) = (⟨a.1.val,h⟩, a.2) :: trim u zs := by simp [trim, h]

theorem trim_drop {a : Move n p} (h : ¬ a.1.val < u) :
    trim u (a :: zs) = trim u zs := by simp [trim, h]

theorem trim_length (u : Nat) (zs : List (Move n p)) :
    (trim u zs).length = (Coverage.outer u zs).length := by
  induction zs with
  | nil => rfl
  | cons a zs ih =>
    by_cases h : a.1.val < u
    · rw [trim_keep h]
      simp [Coverage.outer, ih, h]
    · rw [trim_drop h]
      simp [Coverage.outer, ih, h]

theorem length_split (u : Nat) (c : Board n p) (zs : List (Move n p)) :
    (trim u zs).length + (high u c zs).length = zs.length := by
  induction zs generalizing c with
  | nil => rfl
  | cons a zs ih =>
    have h := ih (place c a.1 a.2)
    by_cases small : a.1.val < u
    · rw [trim_keep small]
      simp [high, small]
      omega
    · rw [trim_drop small]
      simpa [high, small, ← Nat.add_assoc] using h

theorem trim_visits (hu : u ≤ n) (zs : List (Move n p)) (d : Fin u) :
    Visits (trim u zs) d ↔ Visits zs (Fin.castLE hu d) := by
  induction zs with
  | nil => simp [trim, Visits]
  | cons a zs ih =>
    by_cases small : a.1.val < u
    · rw [trim_keep small, visits_cons, visits_cons, ih]
      simp [Fin.ext_iff]
    · have ne : a.1 ≠ Fin.castLE hu d := by simp [Fin.ext_iff]; omega
      rw [trim_drop small, visits_cons, ih, or_iff_right ne]

private theorem outer_word {v : Board n p}
    (same : ∀ i : Fin n, i.val < u → c i = v i) (zs : List (Move n p)) :
    word c (Coverage.outer u zs) = word v (Coverage.outer u zs) := by
  induction zs generalizing c v with
  | nil => rfl
  | cons a zs ih =>
    by_cases small : a.1.val < u
    · have next : ∀ i : Fin n, i.val < u → place c a.1 a.2 i = place v a.1 a.2 i :=
        fun i hi => by simp [place, same i hi]
      simpa [Coverage.outer, small, word, same a.1 small] using ih next
    · simpa [Coverage.outer, small] using ih same

/-- The low projection preserves the actual cut board, its low word and
its order as a subsequence of the original word. -/
theorem project (hu : u ≤ n) (same : ∀ j : Fin u, b j = c (Fin.castLE hu j))
    (leg : LegalPath c zs) :
    LegalPath b (trim u zs) ∧
    (∀ j, run b (trim u zs) j = run c zs (Fin.castLE hu j)) ∧
    word b (trim u zs) = word c (Coverage.outer u zs) ∧
    (word b (trim u zs)).Sublist (word c zs) := by
  induction zs generalizing b c with
  | nil => exact ⟨trivial, same, rfl, .refl _⟩
  | cons a zs ih =>
    by_cases small : a.1.val < u
    · let d : Fin u := ⟨a.1.val,small⟩
      have eq : Fin.castLE hu d = a.1 := Fin.ext rfl
      have src : b d = c a.1 := by rw [same, eq]
      have next : ∀ j, place b d a.2 j = place c a.1 a.2 (Fin.castLE hu j) := by
        intro j
        have iff : Fin.castLE hu j = a.1 ↔ j = d := by simp [Fin.ext_iff,d]
        simp [place, iff, same j]
      obtain ⟨ok, last, letters, sub⟩ := ih next leg.2
      have step : Legal b (d,a.2) := by
        refine ⟨fun h => leg.1.1 (src.symm.trans h), ?_⟩
        intro j lt
        have clear := leg.1.2 (Fin.castLE hu j) lt
        simpa only [same j, src] using clear
      rw [trim_keep small]
      refine ⟨⟨step, ok⟩, last, ?_, ?_⟩
      · have old : Coverage.outer u (a :: zs) = a :: Coverage.outer u zs := by
          simp [Coverage.outer, small]
        rw [old, word, word]
        change edge (b d) a.2 :: _ = _
        rw [src, letters]
      · rw [word, word]
        change List.Sublist (edge (b d) a.2 :: _) _
        rw [src]
        exact sub.cons_cons _
    · have stay : ∀ j : Fin n, j.val < u → place c a.1 a.2 j = c j := by
        intro j hj
        simp [place, show j ≠ a.1 by omega]
      have next : ∀ j, b j = place c a.1 a.2 (Fin.castLE hu j) := by
        intro j
        rw [stay _ j.isLt, same]
      obtain ⟨ok, last, letters, sub⟩ := ih next leg.2
      rw [trim_drop small]
      refine ⟨ok, last, ?_, sub.cons _⟩
      have skip : Coverage.outer u (a :: zs) = Coverage.outer u zs := by
        simp [Coverage.outer, small]
      rw [skip, letters, outer_word stay]

/-- The lower bound from a visit at any time to the largest disk,
starting or ending with the whole tower. -/
theorem pivotLower {a : Board n (i+3)}
    (last : m.val+1 = n) (legal : LegalPath a xs) (seen : Visits xs m)
    (P : Fin (i+3)) (tower : a = (fun _ => P) ∨ run a xs = (fun _ => P)) :
    distance i n + 1 ≤ 2 * xs.length := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r+1 := ⟨m.val, last.symm⟩
  have lm : m = Fin.last r := Fin.ext (by rw [Fin.val_last]; omega)
  subst m
  rcases tower with first | stop
  · have ready : Reach (run a [] ∘ id) (fun _ => P) 0 := by rw [first]; exact Reach.refl _
    simpa using tower_at_visit id (fun _ _ h => h) a [] xs legal seen P ready (tower_lower i _)
  · have ready : Reach (run a xs ∘ id) (fun _ => P) 0 := by rw [stop]; exact Reach.refl _
    simpa using tower_at_visit id (fun _ _ h => h) a xs []
      (by simpa using legal) (by simpa using seen) P ready (tower_lower i _)

/-- Reverse the ending half, including the shared pivot. The two boards
before their respective pivot moves differ only at the pivot disk. -/
theorem returnHalf {a : Board n (i+3)} {ys : List (Move n (i+3))}
    (last : m.val+1 = n) (source : a m = P)
    (legal : LegalPath a ((m,X) :: ys)) (finish : run a ((m,X) :: ys) = (fun _ => X))
    (idle : ¬ Visits ys m) (cost : distance i n = 2*ys.length+1) :
    ∃ back, MetricHalf i X P m back ∧
      run (fun _ => X) back = place a m X ∧
      word (fun _ => X) back = (word (place a m X) ys).reverse ∧
      word (fun _ => X) (back ++ [(m,P)]) = (word a ((m,X) :: ys)).reverse := by
  obtain ⟨step, rest⟩ := legal
  obtain ⟨back, valid, stop, letters, moves⟩ := backwards (place a m X) ys rest
  change run (place a m X) ys = _ at finish
  rw [finish] at valid stop letters
  have len := congrArg List.length letters
  simp only [length_word, List.length_reverse] at len
  have undoStep : Legal (place a m X) (m,P) := by
    simpa only [source] using (undo a (m,X) step).1
  have safe : LegalPath (fun _ => X) (back ++ [(m,P)]) :=
    (legalPath_append ..).mpr ⟨valid, by rw [stop]; exact ⟨undoStep, trivial⟩⟩
  have half : MetricHalf i X P m back :=
    ⟨last, fun h => idle ((moves m).mp h), safe, by rw [len, cost]⟩
  refine ⟨back, half, stop, letters, ?_⟩
  simp [word_append, letters, word, stop, source, place, edge_symm X P]

/-- Split an arbitrary shortest tower transfer at its first largest-disk
move. That move is unique, and both halves with the common pivot are
shortest. The reversed half has the actual reversed edge word. -/
theorem splitFull {moves : List (Move n (i+3))}
    (last : m.val+1 = n) (ne : P ≠ X)
    (legal : LegalPath (fun _ => P) moves) (finish : run (fun _ => P) moves = (fun _ => X))
    (length : moves.length = frameStewart (i+3) n) :
    ∃ left right back, moves = left ++ (m,X) :: right ∧
      ¬ Visits right m ∧ MetricHalf i P X m left ∧ MetricHalf i X P m back ∧
      run (fun _ => X) back = place (run (fun _ => P) left) m X ∧
      word (fun _ => X) back = (word (place (run (fun _ => P) left) m X) right).reverse ∧
      word (fun _ => X) (back ++ [(m,P)]) =
        (word (run (fun _ => P) left) ((m,X) :: right)).reverse := by
  have hit : Visits moves m := by
    apply Classical.byContradiction
    intro idle
    have same := run_stationary (fun _ => P) m moves (fun a ha h => idle ⟨a,ha,h⟩)
    rw [finish] at same
    exact ne same.symm
  obtain ⟨left, D, right, rfl, clean⟩ := first_disk_move m moves hit
  let a := run (fun _ => P) left
  have src : a m = P := run_stationary _ m left clean
  have rest := ((legalPath_append ..).mp legal).2
  rw [run_append] at finish
  have first : LegalPath (fun _ => P) (left ++ [(m,D)]) :=
    (legalPath_append ..).mpr ⟨((legalPath_append ..).mp legal).1, rest.1, trivial⟩
  have lo := pivotLower (i := i) last first ⟨(m,D), by simp, rfl⟩ P (.inl rfl)
  have hi := pivotLower (i := i) last rest ⟨(m,D), List.mem_cons_self, rfl⟩ X (.inr finish)
  rw [← frameStewart_distance, List.length_append, List.length_cons] at length
  simp only [List.length_append, List.length_cons, List.length_nil] at lo hi
  have idle : ¬ Visits right m := by
    intro later
    have tooMuch := pivotLower (i := i) last rest.2 later X (.inr finish)
    omega
  have dx : D = X := by
    have stay := run_stationary (place a m D) m right (fun x hx e => idle ⟨x,hx,e⟩)
    change run (place a m D) right = _ at finish
    rw [finish] at stay
    simpa [place] using stay.symm
  subst D
  have forward : MetricHalf i P X m left :=
    ⟨last, fun ⟨x,hx,e⟩ => clean x hx e, first, by omega⟩
  obtain ⟨back, reverse, board, letters, full⟩ :=
    returnHalf (i := i) last src rest finish idle (by omega)
  exact ⟨left, right, back, rfl, idle, forward, reverse, board, letters, full⟩

end Hanoi.Replay.Metric
