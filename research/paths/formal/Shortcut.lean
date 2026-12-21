module

public import Visitor

@[expose] public section

/-!
Local shortening, strict descent, and return of the peak in a Hanoi path.
Disk indices are zero-based and increase with size.

A move of an omitted inner path supplies an observation of two clear
pegs, not a move of the path being shortened. Larger disks may sit on
either peg. Only their moves are excluded during the interval.
-/

namespace Hanoi.Replay.Shortcut
open Essential

set_option autoImplicit false

variable {n p : Nat}

private theorem same (c : Board n p) (b : Fin n) :
    place c b (c b) = c := by
  funext i
  by_cases h : i = b <;> simp [place, h]

private theorem replace (c : Board n p) (b : Fin n) (X Z : Fin p) :
    place (place c b X) b Z = place c b Z := by
  funext i
  by_cases h : i = b <;> simp [place, h]

/-- With no moves of a larger disk, one can hold `b` on an arbitrary peg
and retain exactly the moves of the smaller disks. -/
theorem freeze {c : Board n p} {b : Fin n} {ms : List (Move n p)}
    (legal : LegalPath c ms) (small : ∀ m ∈ ms, m.1 ≤ b) (X : Fin p) :
    LegalPath (place c b X) (omitDisk b ms) ∧
    run (place c b X) (omitDisk b ms) = place (run c ms) b X := by
  apply Visitor.pin legal
  clear legal
  induction ms generalizing c with
  | nil => simp [Avoids, high]
  | cons m ms ih =>
    have lt : m.1.val < b.val + 1 := by
      have := small m List.mem_cons_self
      omega
    simpa [high, lt] using
      ih (c := place c m.1 m.2) (fun a ha => small a (List.mem_cons_of_mem _ ha))

private theorem shorter {c : Board n p} {b : Fin n} {ms : List (Move n p)}
    (changed : run c ms b ≠ c b) :
    (omitDisk b ms).length < ms.length := by
  apply Visitor.omit_shorter
  apply Classical.byContradiction
  intro none
  apply changed
  apply run_stationary
  exact fun m hm e => none ⟨m, hm, e⟩

/-- A direct move between two clear pegs. If the pegs coincide, the
replacement path is empty. -/
private theorem bridge {c : Board n p} {b : Fin n} {X Z : Fin p}
    (clear : ∀ i, i < b → c i ≠ X ∧ c i ≠ Z) :
    ∃ ds : List (Move n p), LegalPath (place c b X) ds ∧
      run (place c b X) ds = place c b Z ∧
      omitDisk b ds = [] ∧ ds.length ≤ 1 := by
  by_cases eq : X = Z
  · subst Z
    exact ⟨[], trivial, rfl, rfl, Nat.zero_le _⟩
  · refine ⟨[(b,Z)], ⟨⟨by simpa [place] using eq, ?_⟩, trivial⟩,
      replace c b X Z, by simp [omitDisk], Nat.le_refl _⟩
    intro i hi
    change i < b at hi
    simpa [place, Fin.ne_of_lt hi] using clear i hi

/-- Split the interval at a time when the initial and final pegs of
`b` are free of disks of rank at most `b`. A shorter legal path has
the same endpoints and exactly the same list of non-`b` moves. -/
theorem shortcut {c : Board n p} {b : Fin n} {L R : List (Move n p)}
    (legal : LegalPath c (L ++ R))
    (small : ∀ m ∈ L ++ R, m.1 ≤ b)
    (clear : ∀ i, i ≤ b →
      run c L i ≠ c b ∧ run c L i ≠ run c (L ++ R) b) :
    ∃ ds, LegalPath c ds ∧ run c ds = run c (L ++ R) ∧
      omitDisk b ds = omitDisk b (L ++ R) ∧ ds.length < (L ++ R).length := by
  obtain ⟨ll, lr⟩ := (legalPath_append ..).mp legal
  obtain ⟨al, el⟩ := freeze ll (fun a ha => small a (List.mem_append_left R ha)) (c b)
  rw [same] at al el
  obtain ⟨ar, er⟩ := freeze lr (fun a ha => small a (List.mem_append_right L ha))
    (run c (L ++ R) b)
  rw [← run_append, same] at er
  obtain ⟨ds, ad, ed, dropped, bound⟩ :=
    bridge (c := run c L) (b := b) (fun i hi => clear i (by omega))
  refine ⟨omitDisk b L ++ ds ++ omitDisk b R, ?_, ?_, ?_, ?_⟩
  · rw [legalPath_append, legalPath_append, run_append, el, ed]
    exact ⟨⟨al, ad⟩, ar⟩
  · rw [run_append, run_append, el, ed, er, run_append]
  · simpa [omitDisk] using dropped
  · have moved := clear b (Fin.le_refl b)
    have left := shorter moved.1
    rw [run_append] at moved
    have right := shorter (Ne.symm moved.2)
    simp only [List.length_append]
    omega

private theorem keep {ms ds : List (Move n p)} {b i : Fin n}
    (rest : omitDisk b ds = omitDisk b ms) (ne : i ≠ b) (old : Visits ms i) :
    Visits ds i := by
  obtain ⟨m, mem, h⟩ := old
  have remains : m ∈ omitDisk b ms :=
    List.mem_filter.mpr ⟨mem, by simp [h, ne]⟩
  rw [← rest] at remains
  exact ⟨m, (List.mem_filter.mp remains).1, h⟩

/-- Perform the shortcut inside an all-moving path. The outside
visit to `b` is needed when the two endpoint pegs coincide. -/
theorem shortenAll {c : Board n p} {b : Fin n}
    {before L R after : List (Move n p)}
    (legal : LegalPath c (before ++ (L ++ R) ++ after))
    (all : ∀ i, Visits (before ++ (L ++ R) ++ after) i)
    (outside : Visits before b ∨ Visits after b)
    (small : ∀ m ∈ L ++ R, m.1 ≤ b)
    (clear : ∀ i, i ≤ b →
      run (run c before) L i ≠ run c before b ∧
      run (run c before) L i ≠ run (run c before) (L ++ R) b) :
    ∃ ds, LegalPath c (before ++ ds ++ after) ∧
      run c (before ++ ds ++ after) = run c (before ++ (L ++ R) ++ after) ∧
      (∀ i, Visits (before ++ ds ++ after) i) ∧
      (before ++ ds ++ after).length < (before ++ (L ++ R) ++ after).length := by
  rw [legalPath_append, legalPath_append, run_append] at legal
  obtain ⟨⟨pre, mid⟩, post⟩ := legal
  obtain ⟨ds, ld, finish, rest, lt⟩ := shortcut mid small clear
  refine ⟨ds, ?_, ?_, ?_, ?_⟩
  · rw [legalPath_append, legalPath_append, run_append, finish]
    exact ⟨⟨pre, ld⟩, post⟩
  · simp only [run_append] at finish ⊢
    rw [finish]
  · intro i
    rw [visits_append, visits_append]
    by_cases eq : i = b
    · subst i
      exact outside.elim (fun h => .inl (.inl h)) Or.inr
    · have v := all i
      rw [visits_append, visits_append] at v
      exact v.imp (fun h => h.imp id (keep rest eq)) id
  · simp only [List.length_append] at lt ⊢
    omega

/-- The largest old disk outside `Y`; old disks have indices below `u`. -/
def Peak (u : Nat) (Y : Fin p) (c : Board n p) (b : Fin n) : Prop :=
  b.val < u ∧ c b ≠ Y ∧ ∀ i : Fin n, i.val < u → c i ≠ Y → i ≤ b

/-- Each unordered pair away from `Y` is simultaneously clear of old
disks at some cut. No moves need to be inserted at the observation times. -/
def FullCuts (u : Nat) (Y : Fin p) (c : Board n p) (ms : List (Move n p)) : Prop :=
  ∀ X Z, X ≠ Y → Z ≠ Y → X ≠ Z →
    ∃ L R, ms = L ++ R ∧
      ∀ i : Fin n, i.val < u → run c L i ≠ X ∧ run c L i ≠ Z

private theorem high_eq {u : Nat} {c : Board n p} {ms : List (Move n p)} {i : Fin n}
    (old : i.val < u) (gap : ∀ m ∈ ms, i < m.1 → u ≤ m.1.val) :
    high (i.val + 1) c ms = high u c ms := by
  induction ms generalizing c with
  | nil => rfl
  | cons m ms ih =>
    have eq := ih (c := place c m.1 m.2) (fun a ha => gap a (List.mem_cons_of_mem _ ha))
    have cmp : m.1.val < i.val + 1 ↔ m.1.val < u := by
      have := gap m List.mem_cons_self
      omega
    simp only [high, eq, cmp]

/-- Once a largest suffix of the old disks has reached `Y`, it cannot
move again. This uses the optimality of the all-moving path, without
any prescribed endpoint. -/
theorem parkedFrom {u : Nat} {Y : Fin p} {c : Board n p} {r : Nat}
    {before rest : List (Move n p)}
    (legal : LegalPath c (before ++ rest))
    (all : ∀ i, Visits (before ++ rest) i)
    (optimal : ∀ (d : Board n p) (ds : List (Move n p)), LegalPath d ds →
      (∀ i, Visits ds i) → (before ++ rest).length ≤ ds.length)
    (initial : ∀ i : Fin n, i.val < u → c i ≠ Y)
    (start : ∀ i : Fin n, r ≤ i.val → i.val < u → run c before i = Y)
    (avoid : Avoids Y (high u (run c before) rest)) :
    ∀ i : Fin n, r ≤ i.val → i.val < u → ¬ Visits rest i := by
  obtain ⟨pre, post⟩ := (legalPath_append ..).mp legal
  have desc : ∀ k : Nat, ∀ i : Fin n, n - i.val = k → r ≤ i.val → i.val < u →
      ¬ Visits rest i := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i index lt old hit
      have onY := start i lt old
      have early : Visits before i := by
        apply Classical.byContradiction
        intro never
        rw [run_stationary c i before (fun m hm h => never ⟨m, hm, h⟩)] at onY
        exact initial i old onY
      have gap : ∀ m ∈ rest, i < m.1 → u ≤ m.1.val := by
        intro m hm h
        by_cases inner : u ≤ m.1.val
        · exact inner
        · exact False.elim (ih (n - m.1.val) (by omega) m.1 rfl (by omega) (by omega)
            ⟨m, hm, rfl⟩)
      rw [← high_eq old gap] at avoid
      have valid := (Visitor.pin post avoid).1
      rw [← onY, same] at valid
      have shorterPath := optimal c (before ++ omitDisk i rest)
        ((legalPath_append ..).mpr ⟨pre, valid⟩) (by
          intro j
          rw [visits_append]
          by_cases eq : j = i
          · exact .inl (eq.symm ▸ early)
          · exact ((visits_append ..).mp (all j)).imp id (Visitor.visits_omit eq))
      have less := Visitor.omit_shorter hit
      simp only [List.length_append] at shorterPath
      omega
  exact fun i => desc _ i rfl

/-- The suffix above the current peak remains parked. -/
theorem parked {u : Nat} {Y : Fin p} {c : Board n p} {b : Fin n}
    {before rest : List (Move n p)}
    (legal : LegalPath c (before ++ rest))
    (all : ∀ i, Visits (before ++ rest) i)
    (optimal : ∀ (d : Board n p) (ds : List (Move n p)), LegalPath d ds →
      (∀ i, Visits ds i) → (before ++ rest).length ≤ ds.length)
    (initial : ∀ i : Fin n, i.val < u → c i ≠ Y)
    (start : Peak u Y (run c before) b)
    (avoid : Avoids Y (high u (run c before) rest)) :
    ∀ i : Fin n, b < i → i.val < u → ¬ Visits rest i := by
  apply parkedFrom (r := b.val + 1) legal all optimal initial _ avoid
  intro i gt old
  apply Classical.byContradiction
  intro off
  have := start.2.2 i old off
  omega

private theorem clearCut {u : Nat} {Y : Fin p} {c : Board n p}
    {b : Fin n} {ms : List (Move n p)}
    (hp : 3 ≤ p) (start : Peak u Y c b) (cuts : FullCuts u Y c ms)
    (stop : run c ms b ≠ Y) :
    ∃ L R, ms = L ++ R ∧
      ∀ i, i ≤ b → run c L i ≠ c b ∧ run c L i ≠ run c ms b := by
  have rank := start.1
  by_cases eq : c b = run c ms b
  · obtain ⟨Z, zx, zy⟩ := spare_peg hp (c b) Y
    obtain ⟨L, R, split, free⟩ := cuts (c b) Z start.2.1 zy zx.symm
    refine ⟨L, R, split, ?_⟩
    intro i hi
    have off := (free i (by omega)).1
    exact ⟨off, eq ▸ off⟩
  · obtain ⟨L, R, split, free⟩ := cuts (c b) (run c ms b) start.2.1 stop eq
    exact ⟨L, R, split, fun i hi => free i (by omega)⟩

/-- When no larger disks move in the interval, an old peak
must be on `Y` by the end of a full interval if the later inner moves
use every peg other than `Y`. -/
theorem forcedEntry {u : Nat} {Y : Fin p} {c : Board n p} {b : Fin n}
    {before ms after : List (Move n p)}
    (hp : 3 ≤ p)
    (legal : LegalPath c (before ++ ms ++ after))
    (all : ∀ i, Visits (before ++ ms ++ after) i)
    (optimal : ∀ (d : Board n p) (ds : List (Move n p)), LegalPath d ds →
      (∀ i, Visits ds i) → (before ++ ms ++ after).length ≤ ds.length)
    (start : Peak u Y (run c before) b)
    (small : ∀ m ∈ ms, m.1 ≤ b)
    (cuts : FullCuts u Y (run c before) ms)
    (coverage : ∀ X, X ≠ Y →
      ¬ Avoids X (high u (run (run c before) ms) after)) :
    run (run c before) ms b = Y := by
  apply Classical.byContradiction
  intro off
  have later : Visits after b := by
    apply Classical.byContradiction
    intro never
    have tail := ((legalPath_append ..).mp legal).2
    rw [run_append] at tail
    have old := start.1
    exact coverage _ off (locked b (by omega) _ _ tail never)
  obtain ⟨L, R, split, clear⟩ := clearCut hp start cuts off
  subst ms
  obtain ⟨ds, ld, _, moved, short⟩ := shortenAll legal all (Or.inr later) small clear
  exact (Nat.not_lt_of_ge (optimal c _ ld moved)) short

/-- Strict descent of the largest old disk outside `Y`. -/
theorem strictDescent {u : Nat} {Y : Fin p} {c : Board n p} {b g : Fin n}
    {before ms after : List (Move n p)}
    (hp : 3 ≤ p)
    (legal : LegalPath c (before ++ ms ++ after))
    (all : ∀ i, Visits (before ++ ms ++ after) i)
    (optimal : ∀ (d : Board n p) (ds : List (Move n p)), LegalPath d ds →
      (∀ i, Visits ds i) → (before ++ ms ++ after).length ≤ ds.length)
    (start : Peak u Y (run c before) b)
    (stop : Peak u Y (run (run c before) ms) g)
    (initial : ∀ i : Fin n, i.val < u → c i ≠ Y)
    (inner : Avoids Y (high u (run c before) (ms ++ after)))
    (oldOnly : ∀ m ∈ ms, m.1.val < u)
    (cuts : FullCuts u Y (run c before) ms)
    (coverage : ∀ X, X ≠ Y →
      ¬ Avoids X (high u (run (run c before) ms) after)) :
    g < b := by
  have quiet := parked (before := before) (rest := ms ++ after)
    (by simpa [List.append_assoc] using legal)
    (by simpa [List.append_assoc] using all)
    (by simpa [List.append_assoc] using optimal)
    initial start inner
  have small : ∀ m ∈ ms, m.1 ≤ b := by
    intro m hm
    have no : ¬ b < m.1 := fun gt => quiet m.1 gt (oldOnly m hm)
      ⟨m, List.mem_append_left _ hm, rfl⟩
    omega
  have endB := forcedEntry hp legal all optimal start small cuts coverage
  by_cases gt : b < g
  · have stay := run_stationary (run c before) g ms (fun m hm => by
      have bound := small m hm
      omega)
    have off := stop.2.1
    rw [stay] at off
    have le := start.2.2 g stop.1 off
    omega
  · have ne : g ≠ b := fun eq => stop.2.1 (eq.symm ▸ endB)
    omega

/-! ### Raising the peak to the highest old rank -/

/-- A permutation taking `b` to the largest old rank while preserving
the relative order of all other disks. -/
structure Raise (u : Nat) (b : Fin n) where
  f : Fin n → Fin n
  inv : Fin n → Fin n
  left : ∀ i, inv (f i) = i
  right : ∀ i, f (inv i) = i
  top : ∀ i : Fin n, i.val < u → f i ≤ f b
  order : ∀ i j : Fin n, f j < f i → j < i ∨ (i = b ∧ b < j ∧ j.val < u)

private theorem existsRaise {u : Nat} {b : Fin n} (hu : u ≤ n) (old : b.val < u) :
    Nonempty (Raise u b) := by
  let f : Fin n → Fin n := fun i =>
    ⟨if i = b then u - 1 else if b < i ∧ i.val < u then i.val - 1 else i.val, by
      split <;> first | omega | split <;> omega⟩
  let inv : Fin n → Fin n := fun k =>
    ⟨if k.val = u - 1 then b.val else
      if b ≤ k ∧ k.val < u - 1 then k.val + 1 else k.val, by
      split <;> first | omega | split <;> omega⟩
  refine ⟨⟨f, inv, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    apply Fin.ext
    simp only [f, inv, Fin.le_def]
    (repeat' split) <;> omega
  · intro i
    apply Fin.ext
    simp only [f, inv, Fin.lt_def, Fin.ext_iff]
    (repeat' split) <;> omega
  · intro i hi
    simp [f, Fin.le_def]
    (repeat' split) <;> omega
  · intro i j lt
    simp only [f, Fin.lt_def] at lt
    (repeat' split at lt) <;> omega

namespace Raise

variable {u : Nat} {b : Fin n} (t : Raise u b)

/-- Change the disk indices of a board. -/
def board (c : Board n p) : Board n p := c ∘ t.inv

/-- Change the index of the moving disk, keeping its destination. -/
def move (m : Move n p) : Move n p := (t.f m.1, m.2)

private theorem commutes (c : Board n p) (i : Fin n) (Z : Fin p) :
    place (t.board c) (t.f i) Z = t.board (place c i Z) := by
  funext j
  have eq : t.inv j = i ↔ j = t.f i := by
    constructor
    · intro e
      rw [← e, t.right]
    · intro e
      rw [e, t.left]
  simp [place, board, eq]

private theorem lift_visit {xs : List (Move n p)} {k : Fin n} (seen : Visits xs (t.inv k)) :
    Visits (xs.map t.move) k := by
  obtain ⟨a, ha, h⟩ := seen
  exact ⟨t.move a, List.mem_map.mpr ⟨a, ha, rfl⟩, by simp [move, h, t.right]⟩

/-- Before the inner path starts only old disks move. Give the raised disk
its position at the cut from the outset and omit all its earlier moves. -/
private theorem beforeCut {c : Board n p} {ms : List (Move n p)}
    (legal : LegalPath c ms) (old : ∀ m ∈ ms, m.1.val < u) (X : Fin p) :
    LegalPath (t.board (place c b X)) ((omitDisk b ms).map t.move) ∧
    run (t.board (place c b X)) ((omitDisk b ms).map t.move) =
      t.board (place (run c ms) b X) := by
  induction ms generalizing c with
  | nil => exact ⟨trivial, rfl⟩
  | cons m ms ih =>
    obtain ⟨i, Z⟩ := m
    have bound : i.val < u := old (i,Z) List.mem_cons_self
    obtain ⟨step, rest⟩ := legal
    have tail := ih rest (fun a ha => old a (List.mem_cons_of_mem _ ha))
    by_cases h : i = b
    · subst i
      simpa [omitDisk, run, replace] using tail
    · have commute : place (place c b X) i Z = place (place c i Z) b X := by
        funext j
        by_cases e : j = i
        · subst j
          simp [place, h]
        · simp [place, e]
      have ok : Legal (t.board (place c b X)) (t.f i,Z) := by
        refine ⟨by simpa [board, place, t.left, h] using step.1, ?_⟩
        intro k lt
        change k < t.f i at lt
        have ord := t.order i (t.inv k) (by rw [t.right]; exact lt)
        have ki : t.inv k < i := ord.resolve_right (fun bad => h bad.1)
        have kb : t.inv k ≠ b := by
          intro eq
          have top := t.top i bound
          have sameRank : t.f b = k := (congrArg t.f eq).symm.trans (t.right k)
          rw [sameRank] at top
          omega
        simpa [board, place, t.left, h, kb] using step.2 (t.inv k) ki
      have keep : omitDisk b ((i,Z) :: ms) = (i,Z) :: omitDisk b ms := by
        simp [omitDisk, h]
      rw [keep, List.map_cons]
      change (Legal _ (t.f i,Z) ∧ LegalPath (place _ (t.f i) Z) _) ∧
        run (place _ (t.f i) Z) _ = _
      rw [t.commutes, commute]
      exact ⟨⟨ok, tail.1⟩, tail.2⟩

/-- After the cut the only reversed comparisons involve `b` and
a larger old disk permanently parked on `Y`. -/
private theorem afterCut {Y : Fin p} {c : Board n p} {ms : List (Move n p)}
    (legal : LegalPath c ms)
    (atY : ∀ i : Fin n, b < i → i.val < u → c i = Y)
    (still : ∀ i : Fin n, b < i → i.val < u → ¬ Visits ms i)
    (off : ∀ L R, ms = L ++ R → run c L b ≠ Y) :
    LegalPath (t.board c) (ms.map t.move) := by
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨i, Z⟩ := m
    obtain ⟨step, rest⟩ := legal
    have tail : ∀ L R, ms = L ++ R → run (place c i Z) L b ≠ Y :=
      fun L R eq => off ((i,Z) :: L) R (by simp [eq])
    have ok : Legal (t.board c) (t.f i,Z) := by
      refine ⟨by simpa [board, t.left] using step.1, ?_⟩
      intro k lt
      change k < t.f i at lt
      rcases t.order i (t.inv k) (by rw [t.right]; exact lt) with earlier | ⟨eq, gt, old⟩
      · simpa [board, t.left] using step.2 (t.inv k) earlier
      · subst i
        have src : c b ≠ Y := off [] _ rfl
        have dst : Z ≠ Y := by simpa [place, run] using tail [] ms rfl
        simpa [board, t.left, atY _ gt old] using And.intro src.symm dst.symm
    rw [List.map_cons]
    refine ⟨ok, ?_⟩
    change LegalPath (place (t.board c) (t.f i) Z) _
    rw [t.commutes]
    apply ih rest _ _ tail
    · intro j gt old
      have ne : j ≠ i := fun eq => still j gt old ⟨_, List.mem_cons_self, eq.symm⟩
      simpa [place, ne] using atY j gt old
    · intro j gt old hit
      exact still j gt old ((visits_cons ..).mpr (Or.inr hit))

end Raise

/-- The peak at the start of the inner path must eventually enter `Y`.
Here `before` consists of old moves only. A prior observation vacated
each peg other than `Y`, and the later inner moves use all those pegs. -/
theorem peakReturns {u : Nat} {Y : Fin p} {c : Board n p} {b : Fin n}
    {before rest : List (Move n p)}
    (hu : u ≤ n)
    (legal : LegalPath c (before ++ rest))
    (all : ∀ i, Visits (before ++ rest) i)
    (optimal : ∀ (d : Board n p) (ds : List (Move n p)), LegalPath d ds →
      (∀ i, Visits ds i) → (before ++ rest).length ≤ ds.length)
    (initial : ∀ i : Fin n, i.val < u → c i ≠ Y)
    (start : Peak u Y (run c before) b)
    (avoid : Avoids Y (high u (run c before) rest))
    (oldOnly : ∀ m ∈ before, m.1.val < u)
    (observed : ∀ X, X ≠ Y → ∃ L R, before = L ++ R ∧
      ∀ i : Fin n, i.val < u → run c L i ≠ X)
    (coverage : ∀ X, X ≠ Y → ¬ Avoids X (high u (run c before) rest)) :
    ∃ L R, rest = L ++ R ∧ run (run c before) L b = Y := by
  apply Classical.byContradiction
  intro never
  have old := start.1
  obtain ⟨pre, post⟩ := (legalPath_append ..).mp legal
  have hit : Visits before b := by
    obtain ⟨L, R, split, clear⟩ := observed (c b) (initial b old)
    apply Classical.byContradiction
    intro none
    rw [split, visits_append] at none
    exact (clear b old) (run_stationary _ _ _ (fun m hm h => none (.inl ⟨m, hm, h⟩)))
  have late : Visits rest b := by
    apply Classical.byContradiction
    intro missed
    exact coverage _ start.2.1 (locked b (by omega) _ _ post missed)
  obtain ⟨t⟩ := existsRaise hu old
  have atY : ∀ i : Fin n, b < i → i.val < u → run c before i = Y := by
    intro i gt rank
    apply Classical.byContradiction
    intro off
    have := start.2.2 i rank off
    omega
  have still := parked legal all optimal initial start avoid
  obtain ⟨valid, finish⟩ := t.beforeCut pre oldOnly (run c before b)
  rw [same] at finish
  have tail := t.afterCut post atY still (fun L R h eq => never ⟨L, R, h, eq⟩)
  have length := optimal _ (((omitDisk b before).map t.move) ++ rest.map t.move)
    ((legalPath_append ..).mpr ⟨valid, by rw [finish]; exact tail⟩) (by
      intro k
      rw [visits_append]
      by_cases eq : t.inv k = b
      · exact .inr (t.lift_visit (by rw [eq]; exact late))
      · exact ((visits_append ..).mp (all (t.inv k))).imp
          (fun h => t.lift_visit (Visitor.visits_omit eq h)) (fun h => t.lift_visit h))
  have less := Visitor.omit_shorter hit
  simp only [List.length_append, List.length_map] at length
  omega

end Hanoi.Replay.Shortcut
