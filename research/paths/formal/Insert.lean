module

public import HanoiReplaySelect
public import HanoiReplayClip
public import HanoiGrosu

@[expose] public section

/-!
# Inserting a smallest disk at a cut

If two different pegs are unused by moves on the respective sides of a
cut, a new smallest disk can move exactly once between them. The boards
may have stationary disks on either peg. The final result applies this
construction to the third cost interval.
-/

namespace Hanoi.Replay.Insert
open Essential

set_option autoImplicit false

variable {n p k q u : Nat}

private def liftMove (m : Move n p) : Move (1+n) p := (Fin.natAdd 1 m.1, m.2)

private def withSmall (X : Fin p) (c : Board n p) : Board (1+n) p :=
  stack (fun _ => X) c

private theorem fixed {c : Board n p} {ms : List (Move n p)} {X : Fin p}
    (legal : LegalPath c ms) (free : Avoids X (word c ms)) :
    LegalPath (withSmall X c) (ms.map liftMove) ∧
    run (withSmall X c) (ms.map liftMove) = withSmall X (run c ms) := by
  induction ms generalizing c with
  | nil => exact ⟨trivial, rfl⟩
  | cons m ms ih =>
    obtain ⟨i, Z⟩ := m
    have both := free (edge (c i) Z) List.mem_cons_self
    have clear : X ≠ c i ∧ X ≠ Z := by
      unfold edge at both
      split at both <;> simp only at both <;> omega
    have tail := ih legal.2 (fun e he => free e (List.mem_cons_of_mem _ he))
    have step : Legal (withSmall X c) (Fin.natAdd 1 i,Z) :=
      (legal_right ..).mpr ⟨legal.1, fun _ => clear⟩
    simpa only [withSmall, List.map_cons, liftMove, LegalPath, run, place_right]
      using And.intro (And.intro step tail.1) tail.2

private theorem staysMoved {ms : List (Move n p)} {i : Fin n}
    (h : Visits ms i) : Visits (ms.map liftMove) (Fin.natAdd 1 i) := by
  obtain ⟨a, mem, eq⟩ := h
  exact ⟨liftMove a, List.mem_map.mpr ⟨a, mem, rfl⟩, by simp [liftMove, eq]⟩

/-- The new disk moves exactly once, with every original move replayed
on its original peg pair. -/
theorem oneMore {c : Board n p} {L R : List (Move n p)} {X Z : Fin p}
    (legal : LegalPath c (L ++ R))
    (all : ∀ i, Visits (L ++ R) i)
    (ne : X ≠ Z) (left : Avoids X (word c L))
    (right : Avoids Z (word (run c L) R)) :
    ∃ (d : Board (1+n) p) (ds : List (Move (1+n) p)), LegalPath d ds ∧
      (∀ i, Visits ds i) ∧ ds.length = (L ++ R).length + 1 := by
  obtain ⟨pl, pr⟩ := (legalPath_append ..).mp legal
  obtain ⟨ll, done⟩ := fixed pl left
  have rr := (fixed pr right).1
  let z : Fin 1 := ⟨0, Nat.zero_lt_succ _⟩
  refine ⟨withSmall X c,
    L.map liftMove ++ (z.castAdd n,Z) :: R.map liftMove, ?_, ?_, ?_⟩
  · rw [legalPath_append, done, LegalPath]
    simp only [withSmall, legal_left, place_left]
    have changed : place (fun _ : Fin 1 => X) z Z = fun _ => Z := by
      funext j
      have eq : j = z := by omega
      simp [place, eq]
    rw [changed]
    exact ⟨ll, ⟨ne, by intro j lt; change j < z at lt; omega⟩, rr⟩
  · intro i
    induction i using Fin.addCases with
    | left j =>
      have eq : j = z := by omega
      subst j
      exact (visits_append ..).mpr (.inr ((visits_cons ..).mpr (.inl rfl)))
    | right j =>
      rw [visits_append, visits_cons]
      exact ((visits_append ..).mp (all j)).imp staysMoved (fun h => .inr (staysMoved h))
  · simp only [List.length_append, List.length_cons, List.length_map]
    omega

/-- A cut in a word of unordered peg pairs, with an unused peg on each side. -/
def FreeCut (W : Word p) (X Z : Fin p) : Prop :=
  ∃ A B, W = A ++ B ∧ Avoids X A ∧ Avoids Z B

/-- A shortest all-moving path cannot admit this cut when one more disk
increases its optimal cost by at least two. -/
theorem noFreeCut {c : Board n p} {ms : List (Move n p)} {X Z : Fin p}
    (legal : LegalPath c ms) (all : ∀ i, Visits ms i)
    (lower : EssentialLowerBound (1+n) p (ms.length+2))
    (ne : X ≠ Z) : ¬ FreeCut (word c ms) X Z := by
  rintro ⟨A, B, split, left, right⟩
  let L := ms.take A.length
  let R := ms.drop A.length
  have eq : L ++ R = ms := List.take_append_drop ..
  have boundary : A.length ≤ ms.length := by
    have h := congrArg List.length split
    simp only [List.length_append, length_word] at h
    omega
  have size : (word c L).length = A.length := by
    simp [L, Nat.min_eq_left boundary]
  have words : word c L ++ word (run c L) R = A ++ B := by
    rw [← word_append, eq, split]
  rw [← List.append_inj_left words size] at left
  rw [← List.append_inj_right words size] at right
  obtain ⟨d, ds, ok, moved, len⟩ := oneMore (eq.symm ▸ legal)
    (by rw [eq]; exact all) ne left right
  rw [eq] at len
  have cost := lower d ds ok moved
  omega

/-- On the third interval the two-units gap follows directly from the
twice-minus-pairs estimate. The physical number of pegs here is `q+1`. -/
theorem levelThree {c : Board k (q+1)} {ms : List (Move k (q+1))} {X Z : Fin (q+1)}
    (legal : LegalPath c ms) (all : ∀ i, Visits ms i)
    (cost : ms.length + IntervalBound.tri q ≤ 2*k)
    (ne : X ≠ Z) : ¬ FreeCut (word c ms) X Z := by
  apply noFreeCut legal all _ ne
  intro d ds ld moved
  have bound := Grosu.twice_minus_pairs (1+k) q d ds ld moved
  omega

private theorem pullAvoids {τ : Fin q → Fin p} {W : Word q} {X : Fin q}
    (h : Avoids (τ X) (W.map (renameEdge τ))) : Avoids X W := by
  intro e he
  have clear := h (renameEdge τ e) (List.mem_map.mpr ⟨e, he, rfl⟩)
  unfold renameEdge edge at clear
  split at clear <;> simp only at clear
  · exact ⟨fun eq => clear.1 (congrArg τ eq), fun eq => clear.2 (congrArg τ eq)⟩
  · exact ⟨fun eq => clear.2 (congrArg τ eq), fun eq => clear.1 (congrArg τ eq)⟩

private theorem pullCut {τ : Fin q → Fin p} {W : Word q} {X Z : Fin q}
    (cut : FreeCut (W.map (renameEdge τ)) (τ X) (τ Z)) : FreeCut W X Z := by
  obtain ⟨A, B, split, left, right⟩ := cut
  refine ⟨W.take A.length, W.drop A.length, (List.take_append_drop ..).symm, ?_, ?_⟩
  · apply pullAvoids (τ := τ)
    rwa [List.map_take, split, List.take_left]
  · apply pullAvoids (τ := τ)
    rwa [List.map_drop, split, List.drop_left]

theorem zero {i : Fin n} {ms : List (Move n p)}
    (h : movesOf [i] ms = 0) : ¬ Visits ms i := by
  rintro ⟨m, mem, eq⟩
  have pos : 0 < movesOf [i] ms :=
    List.countP_pos_iff.mpr ⟨m, mem, by simp [eq]⟩
  omega

theorem once {i : Fin n} {ms : List (Move n p)}
    (one : movesOf [i] ms = 1) :
    ∃ L Z R, ms = L ++ (i,Z) :: R ∧ ¬ Visits L i ∧ ¬ Visits R i := by
  have pos : 0 < movesOf [i] ms := by omega
  obtain ⟨m, mem, eq⟩ := List.countP_pos_iff.mp pos
  have hit : Visits ms i := ⟨m, mem, by simpa using eq⟩
  obtain ⟨L, Z, R, split, idle⟩ := first_disk_move i ms hit
  have count : movesOf [i] L + (movesOf [i] R + 1) = 1 := by
    rw [split] at one
    simpa [movesOf, List.countP_append, List.countP_cons] using one
  exact ⟨L, Z, R, split, zero (by omega), zero (by omega)⟩

/-- The cut is at a low move. Its source was blocked by `i`, and the
final peg of `f` is blocked from that move on. The two disks may coincide. -/
private theorem fromOccupants {i f : Fin n} {T : Fin p}
    {c : Board n p} {L R : List (Move n p)}
    (legal : LegalPath c (L ++ (i,T) :: R))
    (oi : i.val < u) (of' : f.val < u) (early : ¬ Visits L i) (late : ¬ Visits R f) :
    FreeCut (high u c (L ++ (i,T) :: R)) (c i) (run c (L ++ (i,T) :: R) f) := by
  obtain ⟨pl, step, pr⟩ := (legalPath_append ..).mp legal
  have left := locked i (Nat.le_of_lt oi) _ _ pl early
  have right := locked f (Nat.le_of_lt of') _ _ pr late
  rw [high_append, run_append, run]
  rw [run_stationary _ _ _ (fun m hm h => late ⟨m, hm, h⟩)]
  simp only [high, oi, ↓reduceIte]
  exact ⟨_, _, rfl, left, right⟩

/-- A lower disk `f` remains outside although `g` enters `Y`. Both
move exactly once. If `f` starts on `Y`, use the cut at the move of
`g`; otherwise use the cut at the move of `f` itself. -/
theorem strandedCut {c : Board n p} {ms : List (Move n p)}
    {f g : Fin n} {Y : Fin p}
    (legal : LegalPath c ms)
    (fg : f < g) (old : g.val < u)
    (gStart : c g ≠ Y) (gEnd : run c ms g = Y) (fEnd : run c ms f ≠ Y)
    (gOnce : movesOf [g] ms = 1) (fOnce : movesOf [f] ms = 1) :
    ∃ X Z, X ≠ Y ∧ Z ≠ Y ∧ X ≠ Z ∧ FreeCut (high u c ms) X Z := by
  have of' : f.val < u := by omega
  by_cases fStart : c f = Y
  · obtain ⟨L, T, R, split, early, late⟩ := once gOnce
    subst ms
    have here : run c L g = c g :=
      run_stationary _ _ _ (fun m hm h => early ⟨m, hm, h⟩)
    have there : T = Y := by
      rw [run_append, run, run_stationary _ _ _ (fun m hm h => late ⟨m, hm, h⟩)] at gEnd
      simpa [place] using gEnd
    have free := ((legalPath_append ..).mp legal).2.1.2 f fg
    change run c L f ≠ run c L g ∧ run c L f ≠ T at free
    rw [here, there] at free
    have moved : movesOf [f] L ≠ 0 := by
      intro none
      exact free.2 ((Grosu.stationary_of_zero _ _ _ none).trans fStart)
    have count : movesOf [f] L + movesOf [f] ((g,T) :: R) = 1 := by
      simpa only [movesOf, List.countP_append] using fOnce
    have fixedF : ¬ Visits ((g,T) :: R) f := zero (by omega)
    have stays : ¬ Visits R f := fun h => fixedF ((visits_cons ..).mpr (.inr h))
    have different : c g ≠ run c (L ++ (g,T) :: R) f := by
      rw [run_append, run_stationary _ _ _ (fun m hm h => fixedF ⟨m, hm, h⟩)]
      exact free.1.symm
    exact ⟨_, _, gStart, fEnd, different, fromOccupants legal old of' early stays⟩
  · obtain ⟨L, T, R, split, early, late⟩ := once fOnce
    subst ms
    have hit : Visits (L ++ (f,T) :: R) f :=
      ⟨(f,T), List.mem_append_right _ List.mem_cons_self, rfl⟩
    have different := Grosu.single_changes _ _ legal _ hit fOnce
    exact ⟨_, _, fStart, fEnd, different, fromOccupants legal of' of' early late⟩

/-- At third-interval equality, a lower one-move disk must also end on
`Y`. The projection hypothesis is solely an equality of peg-pair words:
the inner path uses the pegs other than `Y`, relabeled by `τ`. -/
theorem thirdSettles {c : Board n p} {ms : List (Move n p)}
    {f g : Fin n} {Y : Fin p}
    {d : Board k (q+1)} {es : List (Move k (q+1))}
    (τ : Fin (q+1) → Fin p)
    (onto : ∀ X, X ≠ Y → ∃ x, τ x = X)
    (projection : (word d es).map (renameEdge τ) = high u c ms)
    (inner : LegalPath d es) (all : ∀ i, Visits es i)
    (cost : es.length + IntervalBound.tri q ≤ 2*k)
    (legal : LegalPath c ms)
    (fg : f < g) (old : g.val < u)
    (gStart : c g ≠ Y) (gEnd : run c ms g = Y)
    (gOnce : movesOf [g] ms = 1) (fOnce : movesOf [f] ms = 1) :
    run c ms f = Y := by
  apply Classical.byContradiction
  intro wrong
  obtain ⟨X, Z, x, z, ne, cut⟩ := strandedCut legal fg old gStart gEnd wrong gOnce fOnce
  obtain ⟨a, rfl⟩ := onto _ x
  obtain ⟨b, rfl⟩ := onto _ z
  rw [← projection] at cut
  exact levelThree inner all cost (fun eq => ne (congrArg τ eq)) (pullCut cut)

/-- The physical version uses only the actual path after the cut.
Old ranks are below `u`. The `k` higher ranks all move and do not use
`Y`. Their third-interval cost is `2*k - choose(q+1,2)` on the remaining
`q+1` pegs. No inner path or peg relabeling needs to be supplied. -/
theorem physicalThirdSettles
    {c : Board (u+k) (q+2)} {ms : List (Move (u+k) (q+2))}
    {f g : Fin (u+k)} {Y : Fin (q+2)}
    (legal : LegalPath c ms)
    (inner : ∀ i : Fin k, Visits ms (Fin.natAdd u i))
    (avoid : Avoids Y (high u c ms))
    (cost : (high u c ms).length + IntervalBound.tri q ≤ 2*k)
    (fg : f < g) (old : g.val < u)
    (gStart : c g ≠ Y) (gEnd : run c ms g = Y)
    (gOnce : movesOf [g] ms = 1) (fOnce : movesOf [f] ms = 1) :
    run c ms f = Y := by
  have play : Plays k (high u c ms) := by
    obtain ⟨xs, lx, words, hits⟩ := projectUpper u c ms legal
    exact ⟨_, xs, lx, fun i => hits i (inner i), words⟩
  obtain ⟨V, hv, split⟩ := play.shrink avoid
  obtain ⟨d, es, le, all, rfl⟩ := hv
  have len := congrArg List.length split
  simp only [List.length_map, length_word] at len
  rw [← len] at cost
  exact thirdSettles (liftPeg Y) (fun X ne => ⟨_, lift_omit Y X ne⟩) split le all cost
    legal fg old gStart gEnd gOnce fOnce

end Hanoi.Replay.Insert
