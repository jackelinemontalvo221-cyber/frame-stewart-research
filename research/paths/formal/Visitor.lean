module

public import HanoiReplay

@[expose] public section

/-!
# The maximum visitor argument for a shortest all-active Hanoi path

Disk ranks are zero-based. In the application, the outer disks have rank
less than u. Only these disks can move before H. The inner disks can already
occupy peg A before H, so the replay must check the *edges* of larger moves,
without excluding stationary larger disks from A.
-/

namespace Hanoi.Replay.Visitor
open Essential

set_option autoImplicit false

variable {n p : Nat} {c : Board n p} {i j : Fin n} {A : Fin p}
  {xs ys : List (Move n p)}

theorem omit_shorter (seen : Visits xs i) : (omitDisk i xs).length < xs.length := by
  obtain ⟨a, ha, hi⟩ := seen
  exact List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp [hi]⟩

theorem visits_omit (ne : j ≠ i) (seen : Visits xs j) : Visits (omitDisk i xs) j := by
  obtain ⟨a, ha, hj⟩ := seen
  exact ⟨a, List.mem_filter.mpr ⟨ha, by simp [hj, ne]⟩, hj⟩

private theorem clear_head {a : Move n p}
    (avoids : Avoids A (high (i.val+1) c (a :: xs))) :
    (i < a.1 → A ≠ c a.1 ∧ A ≠ a.2) ∧
    Avoids A (high (i.val+1) (place c a.1 a.2) xs) := by
  simp only [high] at avoids
  split at avoids
  · exact ⟨fun h => by omega, avoids⟩
  · have clear := avoids _ List.mem_cons_self
    refine ⟨fun _ => ?_, fun e he => avoids e (List.mem_cons_of_mem _ he)⟩
    unfold edge at clear
    split at clear <;> simp only at clear <;> omega

/-- Keep i on A while erasing its moves. Only larger *moves* have to avoid A.
The resulting endpoint is unchanged except possibly at i. -/
theorem pin (legal : LegalPath c xs)
    (avoids : Avoids A (high (i.val+1) c xs)) :
    LegalPath (place c i A) (omitDisk i xs) ∧
    run (place c i A) (omitDisk i xs) = place (run c xs) i A := by
  induction xs generalizing c with
  | nil => exact ⟨trivial, rfl⟩
  | cons a xs ih =>
    obtain ⟨d, dst⟩ := a
    obtain ⟨clear, rest⟩ := clear_head avoids
    have tail := ih legal.2 rest
    by_cases eq : d = i
    · subst d
      have combine : place (place c i dst) i A = place c i A := by
        funext j
        by_cases h : j = i <;> simp [place, h]
      simpa [omitDisk, run, combine] using tail
    · have commute : place (place c d dst) i A = place (place c i A) d dst := by
        funext j
        by_cases h : j = d
        · simp [place, h, eq]
        · simp [place, h]
      have step : Legal (place c i A) (d, dst) := by
        refine ⟨by simpa [place, eq] using legal.1.1, ?_⟩
        intro j lt
        by_cases h : j = i
        · subst j
          simpa [place, eq] using clear lt
        · simpa [place, h, eq] using legal.1.2 j lt
      rw [commute] at tail
      have keep : omitDisk i ((d, dst) :: xs) = (d, dst) :: omitDisk i xs := by
        simp [omitDisk, eq]
      rw [keep]
      exact ⟨⟨step, tail.1⟩, tail.2⟩

/-- A pin can be used to shorten a path with free initial board when i is at A
at the cut and moves on both sides. The cut board and the original suffix
are preserved, including every move of all disks other than i. -/
theorem shorten (legal : LegalPath c (xs ++ ys))
    (active : ∀ d, Visits (xs ++ ys) d)
    (left : Visits xs i) (right : Visits ys i)
    (atCut : run c xs i = A) (clear : Avoids A (high (i.val+1) c xs)) :
    LegalPath (place c i A) (omitDisk i xs ++ ys) ∧
    run (place c i A) (omitDisk i xs) = run c xs ∧
    (∀ d, Visits (omitDisk i xs ++ ys) d) ∧
    (omitDisk i xs ++ ys).length < (xs ++ ys).length := by
  obtain ⟨first, last⟩ := (legalPath_append ..).mp legal
  obtain ⟨leg, eq⟩ := pin first clear
  have same : place (run c xs) i A = run c xs := by
    funext j
    by_cases h : j = i <;> simp [place, h, atCut]
  rw [same] at eq
  refine ⟨(legalPath_append ..).mpr ⟨leg, by rw [eq]; exact last⟩, eq, ?_, ?_⟩
  · intro d
    rw [visits_append]
    by_cases h : d = i
    · exact .inr (h.symm ▸ right)
    · exact ((visits_append ..).mp (active d)).imp_left (visits_omit h)
  · simpa only [List.length_append] using Nat.add_lt_add_right (omit_shorter left) ys.length

/-- On a prefix with only outer moves, excluding larger outer disks from A
at every board excludes A from both endpoints of every larger move. -/
theorem avoids_larger {u : Nat}
    (outer : ∀ a ∈ xs, a.1.val < u)
    (away : Throughout (fun b => ∀ j, i < j → j.val < u → b j ≠ A) c xs) :
    Avoids A (high (i.val+1) c xs) := by
  induction xs generalizing c with
  | nil => simp [Avoids, high]
  | cons a xs ih =>
    have tail := ih (fun b hb => outer b (List.mem_cons_of_mem _ hb)) away.2
    simp only [high]
    split
    · exact tail
    · have lt : i < a.1 := by omega
      have small := outer a List.mem_cons_self
      have src := away.1 a.1 lt small
      have dst : place c a.1 a.2 a.1 ≠ A := by
        cases xs with
        | nil => exact away.2 a.1 lt small
        | cons _ _ => exact away.2.1 a.1 lt small
      simp [place] at dst
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · unfold edge
        split <;> simp only <;> omega
      · exact tail e he

/-- A larger disk uses A after the designated prefix. Thus any smaller disk
seen on A during that prefix still has to move after this observation. -/
theorem must_leave {u : Nat} {zs : List (Move n p)}
    (small : i.val < u) (atCut : run c xs i = A)
    (legal : LegalPath (run c (xs ++ ys)) zs)
    (used : ¬ Avoids A (high u (run c (xs ++ ys)) zs)) :
    Visits (ys ++ zs) i := by
  rw [visits_append]
  by_cases moved : Visits ys i
  · exact .inl moved
  right
  apply Classical.byContradiction
  intro idle
  have safe := locked i (Nat.le_of_lt small) _ _ legal idle
  have eq : run c (xs ++ ys) i = A := by
    rw [run_append, run_stationary _ i ys (fun a h e => moved ⟨a,h,e⟩), atCut]
  rw [eq] at safe
  exact used safe

/-- Maximum visitor lemma. On a shortest path among all legal paths moving
every disk, let pre consist only of disks below the outer cutoff u.
If a disk of rank at least u uses A in post and the ranks in [r,u) start
away from A, then no rank in [r,u) can occupy A during pre, including
its endpoints. The lower cutoff r equals the one-based label of the
initial bottom disk on A in the application. -/
theorem no_heavier_visitors {u r : Nat} {pre post : List (Move n p)}
    (legal : LegalPath c (pre ++ post))
    (active : ∀ i, Visits (pre ++ post) i)
    (optimal : ∀ (b : Board n p) (zs : List (Move n p)),
      LegalPath b zs → (∀ i, Visits zs i) → (pre ++ post).length ≤ zs.length)
    (outer : ∀ a ∈ pre, a.1.val < u)
    (initial : ∀ i : Fin n, r ≤ i.val → i.val < u → c i ≠ A)
    (used : ¬ Avoids A (high u (run c pre) post)) :
    Throughout (fun b => ∀ i : Fin n, r ≤ i.val → i.val < u → b i ≠ A) c pre := by
  -- Induct downwards on rank. All larger outer disks already avoid A.
  have claim : ∀ k : Nat, ∀ i : Fin n, r ≤ i.val → i.val < u → u - i.val ≤ k →
      ∀ xs ys, pre = xs ++ ys → run c xs i ≠ A := by
    intro k
    induction k with
    | zero => intro i lo hi bound; omega
    | succ k ih =>
      intro i lo hi bound xs ys split hit
      have larger : Throughout (fun b => ∀ j, i < j → j.val < u → b j ≠ A) c xs := by
        apply throughout_of_prefixes
        intro ls rs eq j lt hj
        exact ih j (by omega) hj (by omega) ls (rs ++ ys)
          (by rw [split, eq, List.append_assoc])
      have first : ∀ a ∈ xs, a.1.val < u := by
        intro a ha
        exact outer a (by rw [split]; exact List.mem_append.mpr (.inl ha))
      have left : Visits xs i := by
        apply Classical.byContradiction
        intro idle
        rw [run_stationary _ i xs (fun a h e => idle ⟨a,h,e⟩)] at hit
        exact initial i lo hi hit
      have later := ((legalPath_append ..).mp legal).2
      rw [split] at later used
      have right := must_leave hi hit later used
      have regroup : pre ++ post = xs ++ (ys ++ post) := by rw [split, List.append_assoc]
      rw [regroup] at legal active optimal
      obtain ⟨leg, _, all, shorter⟩ :=
        shorten legal active left right hit (avoids_larger first larger)
      exact Nat.not_lt_of_ge (optimal _ _ leg all) shorter
  exact throughout_of_prefixes c pre fun xs ys eq i lo hi => claim u i lo hi (by omega) xs ys eq

/-- A disk already moved, with no larger move yet, can never move again.
Applied at the first move of a group bottom, this gives its single move in W. -/
theorem record_move_is_last (legal : LegalPath c (xs ++ ys))
    (active : ∀ j, Visits (xs ++ ys) j)
    (optimal : ∀ (b : Board n p) (zs : List (Move n p)),
      LegalPath b zs → (∀ j, Visits zs j) → (xs ++ ys).length ≤ zs.length)
    (moved : Visits xs i) (record : ∀ a ∈ xs, a.1 ≤ i) :
    ¬ Visits ys i := by
  intro again
  have low : ∀ a ∈ xs, a.1.val < i.val + 1 := fun a ha => Nat.lt_succ_of_le (record a ha)
  have clear : Avoids (run c xs i) (high (i.val+1) c xs) := by
    apply avoids_larger low
    exact throughout_of_prefixes _ _ (fun _ _ _ j gt lt => by omega)
  obtain ⟨leg, _, all, shorter⟩ := shorten legal active moved again rfl clear
  exact Nat.not_lt_of_ge (optimal _ _ leg all) shorter

end Hanoi.Replay.Visitor
