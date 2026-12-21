module

public import HanoiAllExact
public import HanoiTowerClip

@[expose] public section

/-!
# First group of a tight tower prefix

The peg count is `i+3` in a half path, and `i+4` at a nontrivial split.
Disk ranks are zero-based. The stored prefix excludes the final move of
the largest disk. Tightness applies to the word including this move.
-/

namespace Hanoi.Replay.FirstSplit
open Essential Propagation GrosuCut

set_option autoImplicit false

variable {n p i t r : Nat}

/-- Reverse inequality to the tower clip bound, on every all-moving
subsequence of the original word. -/
def Tight (i n : Nat) (W : Word p) : Prop :=
  ∀ V : Word p, Plays n V → V.Sublist W →
    4 * W.length + (2*i+3) ≤ 4 * V.length + distance i n

/-- A half path from a single tower, stopping at the first move of its
largest disk. `xs` excludes that move and `X` is its destination. -/
structure Half (i : Nat) (P X : Fin (i+3)) (m : Fin n)
    (xs : List (Move n (i+3))) : Prop where
  last : m.val + 1 = n
  idle : ¬ Visits xs m
  legal : LegalPath (fun _ => P) (xs ++ [(m,X)])
  tight : Tight i n (word (fun _ => P) (xs ++ [(m,X)]))

/-- A shortest half path is tight. No optimality assumption will be
needed on an inner projection of a tight path. -/
theorem ofShortest {P X : Fin (i+3)} {m : Fin n} {xs : List (Move n (i+3))}
    (last : m.val + 1 = n) (idle : ¬ Visits xs m)
    (legal : LegalPath (fun _ => P) (xs ++ [(m,X)]))
    (large : i+2 ≤ n) (cost : frameStewart (i+3) n = 2 * xs.length + 1) :
    Half i P X m xs := by
  refine ⟨last, idle, legal, ?_⟩
  intro V play _
  obtain ⟨b, ys, ly, all, rfl⟩ := play
  obtain ⟨f, value, _, bound⟩ := grosu_exact (i+3) n (by omega)
  rw [ite_eq_right (by omega : ¬ n < i+3-1)] at value
  have low := bound b ys ly all
  rw [frameStewart_distance, length_word, length_word]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- The supporting line at a given level. -/
def OnLine (i t n : Nat) : Prop :=
  base i t + 2^t * n = distance i n + 2^t * start i t

theorem support (i t n : Nat) :
    base i t + 2^t * n ≤ distance i n + 2^t * start i t := by
  rw [frameStewart_distance]
  exact plan_support i t (frameStewart_spec i n).1

theorem onLine {i t n : Nat} (lo : start i t ≤ n)
    (hi : n ≤ start i (t+1)) : OnLine i t n := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [next_start] at hi
  have plan := cell_plan i t e (by omega)
  have upper := (frameStewart_spec i _).2 _ plan
  rw [← frameStewart_distance] at upper
  have lower := support i t (start i t + e)
  unfold OnLine
  unfold cost at upper
  rw [Nat.mul_add] at lower ⊢
  omega

private theorem price_next (i t : Nat) : base i t + 2^t * start i (t+1) =
    base i (t+1) + 2^t * start i t := by
  have here := onLine (i := i) (t := t) (n := start i (t+1))
    (by rw [next_start]; omega) (Nat.le_refl _)
  have next := onLine (i := i) (t := t+1) (n := start i (t+1))
    (Nat.le_refl _) (by rw [next_start i (t+1)]; omega)
  unfold OnLine at here next
  omega

private theorem double_rate (t n : Nat) : 2^(t+1)*n = 2*(2^t*n) := by
  rw [Nat.pow_succ]
  ac_rfl

theorem OnLine.lo {i t n : Nat} (eq : OnLine i t n) : start i t ≤ n := by
  cases t with
  | zero =>
    have s : start i 0 = 0 := by cases i <;> simp [start]
    omega
  | succ t =>
    have next := price_next i t
    have low := support i t n
    unfold OnLine at eq
    rw [double_rate, double_rate] at eq
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_lt_mul_of_pos_left bad (Nat.two_pow_pos t)
    omega

theorem OnLine.hi {i t n : Nat} (eq : OnLine i t n) : n ≤ start i (t+1) := by
  have next := price_next i t
  have low := support i (t+1) n
  rw [double_rate, double_rate] at low
  unfold OnLine at eq
  apply Nat.le_of_not_gt
  intro bad
  have := Nat.mul_lt_mul_of_pos_left bad (Nat.two_pow_pos t)
  omega

/-- At a Pascal split, equality on the parent line forces equality on
both child lines, including both endpoints of each cell. -/
theorem onLineSplit (parent : OnLine (i+1) (t+1) n) (hr : r ≤ n)
    (split : distance (i+1) n = 2 * distance (i+1) r + distance i (n-r)) :
    OnLine (i+1) t r ∧ OnLine i (t+1) (n-r) := by
  have a := support (i+1) t r
  have b := support i (t+1) (n-r)
  unfold OnLine at parent ⊢
  rw [base, start, double_rate, double_rate, Nat.mul_add, split] at parent
  rw [double_rate, double_rate] at b ⊢
  have sum : 2^t * r + 2^t * (n-r) = 2^t * n := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hr]
  omega

/-- The amount saved by the inner clip is limited by the length of
*any* removable low prefix. This is the inequality underlying clip_join
with the original tightness inequality retained. -/
theorem charge {c : Board n (i+4)} {A B : List (Move n (i+4))}
    (tight : Tight (i+1) n (word c (A ++ B)))
    (legal : LegalPath c (A ++ B)) (hr : r ≤ n)
    (cover : Covers r B) (empty : high r c A = [])
    {V : Word (i+4)} (play : Plays (n-r) V) (sub : V.Sublist (high r c (A ++ B))) :
    4 * A.length + 4 * (high r c (A ++ B)).length + (2*i+5) ≤
      4 * V.length + distance (i+1) n := by
  rw [high_append, empty, List.nil_append] at sub ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left] at play
  obtain ⟨W, live, inc, size⟩ := reinsert r _ _ ((legalPath_append ..).mp legal).2
    cover sub play
  have bound := tight W live (by
    rw [word_append]
    exact inc.trans (List.sublist_append_right ..))
  rw [length_word, List.length_append] at bound
  omega

theorem chargeLower {c : Board n (i+4)} {A B : List (Move n (i+4))}
    (tight : Tight (i+1) n (word c (A ++ B))) (legal : LegalPath c (A ++ B))
    (hr : r ≤ n) (cover : Covers r B) (empty : high r c A = [])
    {V : Word (i+4)} (play : Plays (n-r) V) (sub : V.Sublist (high r c (A ++ B)))
    (cost : 4 * V.length + distance i (n-r) ≤ 4 * (high r c (A ++ B)).length + (2*i+3)) :
    4 * A.length + 2 + distance i (n-r) ≤ distance (i+1) n := by
  have := charge tight legal hr cover empty play sub
  omega

private theorem prefixLower {P : Fin (i+4)} {d : Fin n} {D : Fin (i+4)}
    {A : List (Move n (i+4))}
    (legal : LegalPath (fun _ => P) (A ++ [(d,D)])) :
    distance (i+1) (d.val+1) ≤ 2*A.length + 1 := by
  let f : Fin (d.val+1) → Fin n := Fin.castLE d.isLt
  have hit : Visits ([] ++ (A ++ [(d,D)])) (f (Fin.last d.val)) :=
    ⟨(d,D), by simp, rfl⟩
  have cost := tower_at_visit f (fun _ _ lt => lt) _ [] (A ++ [(d,D)]) legal hit P
    (Reach.refl _) (tower_lower (i+1) _)
  simp only [List.length_nil, List.length_append, List.length_cons] at cost
  omega

/-- The first group consists of ranks zero through `d`. The original
pre-final prefix is `pre ++ (d,Y)::tail`. No rank in the remaining group
is allowed to use Y. -/
structure Cut (i : Nat) (P X Y : Fin (i+4)) (m d : Fin n)
    (xs pre tail : List (Move n (i+4))) : Prop where
  below : d < m
  source : Y ≠ P
  target : Y ≠ X
  eq : xs = pre ++ (d,Y) :: tail
  early : ∀ a ∈ pre, a.1 < d
  idle : ¬ Visits tail d
  cover : Covers (d.val+1) ((d,Y) :: tail)
  safe : Avoids Y (high (d.val+1) (fun _ => P) (xs ++ [(m,X)]))
  price : distance (i+1) (d.val+1) = 2 * pre.length + 1
  split : distance (i+1) n = 2 * distance (i+1) (d.val+1) + distance i (n-(d.val+1))
  inner : Tight i (n-(d.val+1)) (high (d.val+1) (fun _ => P) (xs ++ [(m,X)]))

variable {P X Y : Fin (i+4)} {m d : Fin n} {xs pre tail : List (Move n (i+4))}

/-- Both the old and inner ranks lie in the corresponding Pascal cells. -/
theorem Cut.cells (cut : Cut i P X Y m d xs pre tail)
    (lo : start (i+1) (t+1) ≤ n) (hi : n ≤ start (i+1) (t+2)) :
    start (i+1) t ≤ d.val+1 ∧ d.val+1 ≤ start (i+1) (t+1) ∧
    start i (t+1) ≤ n-(d.val+1) ∧ n-(d.val+1) ≤ start i (t+2) := by
  have both := onLineSplit (onLine lo hi) d.isLt cut.split
  exact ⟨both.1.lo, both.1.hi, both.2.lo, both.2.hi⟩

/-- The final move clears the two endpoint pegs. -/
theorem Half.clear {P X : Fin (i+3)} {xs : List (Move n (i+3))}
    (h : Half i P X m xs) (j : Fin n) (lt : j < m) :
    run (fun _ => P) xs j ≠ P ∧ run (fun _ => P) xs j ≠ X := by
  have valid := ((legalPath_append ..).mp h.legal).2.1.2 j lt
  have fixed := run_stationary (fun _ => P) m xs
    (fun a ha e => h.idle ⟨a, ha, e⟩)
  simpa only [fixed] using valid

theorem Half.active {P X : Fin (i+3)} {xs : List (Move n (i+3))}
    (h : Half i P X m xs) (j : Fin n) : Visits (xs ++ [(m,X)]) j := by
  rw [visits_append]
  by_cases eq : j = m
  · exact .inr ⟨_, List.mem_cons_self, eq.symm⟩
  · left
    apply Classical.byContradiction
    intro miss
    have last := h.last
    exact (h.clear j (by omega)).1
      (run_stationary _ j xs (fun a ha e => miss ⟨a, ha, e⟩))

private theorem lowFirst (h : Half (i+1) P X m xs) (lt : d < m) :
    Visits xs d := by
  rcases (visits_append ..).mp (h.active d) with seen | ⟨a, ha, eq⟩
  · exact seen
  · have main : a = (m,X) := List.mem_singleton.mp ha
    rw [main] at eq
    have md : m = d := eq
    omega

/-- The witness used for the lower charge need not be the actual first
landing peg. After equality, the first landing itself will work. -/
private theorem compare (h : Half (i+1) P X m xs)
    (lt : d < m) {D : Fin (i+4)} (dp : D ≠ P) (dx : D ≠ X)
    (off : ∀ j, d < j → ¬ AtPeg (fun _ => P) xs j D) :
    ∃ V : Word (i+4), Plays (n-(d.val+1)) V ∧
      V.Sublist (high (d.val+1) (fun _ => P) (xs ++ [(m,X)])) ∧
      4 * V.length + distance i (n-(d.val+1)) ≤
        4 * (high (d.val+1) (fun _ => P) (xs ++ [(m,X)])).length + (2*i+3) := by
  have idle := run_stationary (fun _ => P) m xs
    (fun a ha e => h.idle ⟨a, ha, e⟩)
  have safe : Avoids D (high (d.val+1) (fun _ => P) (xs ++ [(m,X)])) := by
    rw [high_append]
    apply Avoids.append (avoid_high off)
    simp only [high, idle, ite_eq_right (show ¬ m.val < d.val+1 by omega)]
    exact Avoids.single dp.symm dx.symm
  exact (clip_upper (q := i+2) (tower_clip i) d.isLt P D _ (fun _ _ => rfl)
    h.legal (fun j _ => h.active j) safe).2

private theorem emptyPrefix (P : Fin p) {A : List (Move n p)}
    (small : ∀ a ∈ A, a.1.val < r) : high r (fun _ => P) A = [] := by
  apply high_idle
  rintro j ge ⟨a, ha, eq⟩
  have := small a ha
  omega

/-- The starting tower forces the first group. In particular its bottom
moves once. If it moved again, the prefix including its first move
would give a strictly stronger charge against the same upper clip. -/
theorem Half.firstCut (h : Half (i+1) P X m xs) (pos : 0 < m.val) :
    ∃ d Y pre tail, Cut i P X Y m d xs pre tail := by
  let c : Board n (i+4) := fun _ => P
  obtain ⟨d, D, dm, dp, dx, off, hit⟩ :=
    visitor_cut c P X m xs rfl h.last pos h.idle h.clear
  obtain ⟨V, play, sub, upper⟩ := compare h dm dp dx off
  obtain ⟨pre, Y, tail, split, idle⟩ := first_disk_move d xs (lowFirst h dm)
  subst xs
  have first : LegalPath c (pre ++ (d,Y) :: tail) := ((legalPath_append ..).mp h.legal).1
  obtain ⟨lp, rest⟩ := (legalPath_append ..).mp first
  have no : ¬ Visits pre d := fun ⟨a, ha, eq⟩ => idle _ ha eq
  have keep (j : Fin n) (ge : d ≤ j) : ¬ Visits pre j := by
    by_cases e : j = d
    · exact e.symm ▸ no
    exact (barrier d j (by omega) c pre lp no).1 rfl
  have early : ∀ a ∈ pre, a.1 < d := by
    intro a ha
    have : ¬ d ≤ a.1 := fun ge => keep a.1 ge ⟨a, ha, rfl⟩
    omega
  have cover : Covers (d.val+1) ((d,Y) :: tail) := by
    intro j low
    by_cases eq : j = d
    · exact ⟨_, List.mem_cons_self, eq.symm⟩
    obtain ⟨v, ge, vm, on⟩ := hit j (by omega)
    have later := on.split.resolve_left (fun seen =>
      (h.clear j (by omega)).1 ((seen.start_of_idle (keep v ge)).symm))
    have active := ((visits_append ..).mp (lowFirst h vm)).resolve_left (keep v ge)
    apply later.activation rest (show j < v by omega) active
    rw [run_append]
  have full : Covers (d.val+1) (((d,Y) :: tail) ++ [(m,X)]) :=
    fun j low => (visits_append ..).mpr (.inl (cover j low))
  have empty : high (d.val+1) c pre = [] :=
    emptyPrefix P (fun a ha => by have := early a ha; omega)
  have legal := h.legal
  have tight := h.tight
  rw [List.append_assoc] at legal tight sub upper
  have lower := chargeLower (r := d.val+1) tight legal d.isLt full empty play sub upper
  have head : LegalPath c (pre ++ [(d,Y)]) :=
    ((legalPath_append _ (pre ++ [(d,Y)]) tail).mp (by simpa using first)).1
  have price := prefixLower (P := P) head
  have fs := frameStewart_recurrence.2.2.1 i (d.val+1) (n-(d.val+1)) (by omega)
  rw [Nat.add_sub_of_le d.isLt, ← frameStewart_distance (i+1),
    ← frameStewart_distance (i+1), ← frameStewart_distance i] at fs
  have exactPrice : distance (i+1) (d.val+1) = 2 * pre.length + 1 := by omega
  have exactSplit : distance (i+1) n =
      2 * distance (i+1) (d.val+1) + distance i (n-(d.val+1)) := by omega
  have idleAfter : ¬ Visits tail d := by
    intro again
    have extended : Covers (d.val+1) (tail ++ [(m,X)]) := by
      intro j low
      apply (visits_append ..).mpr
      left
      by_cases eq : j = d
      · exact eq.symm ▸ again
      exact ((visits_cons ..).mp (cover j low)).resolve_left (fun e => eq e.symm)
    have extra : high (d.val+1) c (pre ++ [(d,Y)]) = [] := by
      rw [high_append, empty]
      simp [high]
    have changed : pre ++ (((d,Y) :: tail) ++ [(m,X)]) =
        (pre ++ [(d,Y)]) ++ (tail ++ [(m,X)]) := by simp
    rw [changed] at legal tight sub upper
    have bad := chargeLower (r := d.val+1) tight legal d.isLt extended extra play sub upper
    simp only [List.length_append, List.length_cons, List.length_nil] at bad
    omega
  have origin : run c pre d = P := run_stationary _ _ _ idle
  have yp : Y ≠ P := by
    have ne : run c pre d ≠ Y := rest.1.1
    exact (origin ▸ ne).symm
  have yx : Y ≠ X := by
    have endD : run c (pre ++ (d,Y) :: tail) d ≠ X := (h.clear d dm).2
    rw [run_append, run, run_stationary _ _ _ (fun a ha e => idleAfter ⟨a, ha, e⟩)]
      at endD
    simpa [place] using endD
  refine ⟨d, Y, pre, tail, dm, yp, yx, rfl, early, idleAfter, cover, ?_,
    exactPrice, exactSplit, ?_⟩
  · let atCut := place (run c pre) d Y
    have late : ¬ Visits (tail ++ [(m,X)]) d := by
      rw [visits_append]
      exact fun h => h.elim idleAfter (fun ⟨a, mem, eq⟩ => by
        have ea := List.mem_singleton.mp mem
        rw [ea] at eq
        exact (Fin.ne_of_lt dm) eq.symm)
    have ok : LegalPath atCut (tail ++ [(m,X)]) :=
      ((legalPath_append ..).mp legal).2.2
    have away := locked d (Nat.le_succ d.val) _ _ ok late
    have atY : atCut d = Y := by simp [atCut, place]
    rw [atY] at away
    rw [List.append_assoc, high_append, empty, List.nil_append, List.cons_append]
    simpa [high, atCut] using away
  · rw [List.append_assoc]
    intro W visit inc
    have value := charge (r := d.val+1) tight legal d.isLt full empty visit inc
    omega

/-! ### Actual inner moves and the reduced tight half -/

variable {k : Nat}

/-- Lift the disk number and reinsert the unused peg in its original place. -/
def liftMove (r : Nat) (Y : Fin (p+2)) (a : Move k (p+1)) : Move (r+k) (p+2) :=
  (Fin.natAdd r a.1, liftPeg Y a.2)

private theorem projectStep {Y : Fin (p+2)}
    {c : Board (r+k) (p+2)} {b : Board k (p+1)}
    {j : Fin k} {Z : Fin (p+2)}
    (matchPeg : ∀ l, c (Fin.natAdd r l) = liftPeg Y (b l))
    (legal : Legal c (Fin.natAdd r j, Z)) (off : Z ≠ Y) :
    Legal b (j, omitPeg Y Z) := by
  have src : c (Fin.natAdd r j) ≠ Z := legal.1
  refine ⟨?_, ?_⟩
  · intro eq
    exact src ((matchPeg j).trans ((congrArg (liftPeg Y) eq).trans (lift_omit Y Z off)))
  · intro l lt
    change l < j at lt
    have free := legal.2 (Fin.natAdd r l) (by simp [Fin.lt_def]; omega)
    exact ⟨fun eq => free.1 ((matchPeg l).trans
      ((congrArg (liftPeg Y) eq).trans (matchPeg j).symm)),
      fun eq => free.2 ((matchPeg l).trans
        ((congrArg (liftPeg Y) eq).trans (lift_omit Y Z off)))⟩

/-- Projection preserves actual disk identities as well as the word.
Only the projected moves are required to avoid Y. -/
theorem projectMoves {Y : Fin (p+2)}
    {c : Board (r+k) (p+2)} {b : Board k (p+1)} {ms : List (Move (r+k) (p+2))}
    (matchPeg : ∀ l, c (Fin.natAdd r l) = liftPeg Y (b l))
    (legal : LegalPath c ms) (safe : Avoids Y (high r c ms)) :
    ∃ ys : List (Move k (p+1)), LegalPath b ys ∧
      (∀ l, run c ms (Fin.natAdd r l) = liftPeg Y (run b ys l)) ∧
      ys.map (liftMove r Y) = ms.filter (fun a => decide (r ≤ a.1.val)) ∧
      (word b ys).map (renameEdge (liftPeg Y)) = high r c ms := by
  induction ms generalizing c b with
  | nil => exact ⟨[], trivial, matchPeg, rfl, rfl⟩
  | cons a ms ih =>
    obtain ⟨j, Z⟩ := a
    obtain ⟨step, rest⟩ := legal
    induction j using Fin.addCases with
    | left j =>
      have small : (j.castAdd k).val < r := j.isLt
      have align : ∀ l, place c (j.castAdd k) Z (Fin.natAdd r l) = liftPeg Y (b l) := by
        intro l
        have ne : Fin.natAdd r l ≠ j.castAdd k := by simp [Fin.ext_iff]; omega
        simpa [place, ne] using matchPeg l
      rw [high, ite_eq_left small] at safe
      obtain ⟨ys, valid, endAt, moves, letters⟩ := ih align rest safe
      refine ⟨ys, valid, endAt, ?_, ?_⟩
      · rwa [List.filter_cons_of_neg (by simp)]
      · rwa [high, ite_eq_left small]
    | right j =>
      have big : ¬ (Fin.natAdd r j).val < r := by simp
      rw [high, ite_eq_right big] at safe
      obtain ⟨⟨_, off⟩, avoids⟩ := safe.step
      have ok := projectStep matchPeg step off
      have align : ∀ l, place c (Fin.natAdd r j) Z (Fin.natAdd r l) =
          liftPeg Y (place b j (omitPeg Y Z) l) := by
        intro l
        have eq : Fin.natAdd r l = Fin.natAdd r j ↔ l = j := by simp [Fin.ext_iff]
        by_cases same : l = j
        · subst l
          simp [place, lift_omit Y Z off]
        · simp [place, same, eq, matchPeg]
      obtain ⟨ys, valid, endAt, moves, letters⟩ := ih align rest avoids
      refine ⟨(j,omitPeg Y Z) :: ys, ⟨ok,valid⟩, endAt, ?_, ?_⟩
      · rw [List.filter_cons_of_pos (by simp), List.map_cons, moves]
        simp [liftMove, lift_omit Y Z off]
      · rw [high, ite_eq_right big, word, List.map_cons, letters, rename_edge,
          lift_omit Y Z off, matchPeg]

/-- The exact reduced prefix, together with its embedding into the
original path before the largest disk moves. -/
structure Inner (i r : Nat) (P X Y : Fin (i+4)) (m : Fin (r+k)) (j : Fin k)
    (xs : List (Move (r+k) (i+4))) (ys : List (Move k (i+3))) : Prop where
  half : Half i (omitPeg Y P) (omitPeg Y X) j ys
  index : Fin.natAdd r j = m
  moves : ys.map (liftMove r Y) = xs.filter (fun a => decide (r ≤ a.1.val))
  finish : ∀ l, run (fun _ => P) xs (Fin.natAdd r l) =
    liftPeg Y (run (fun _ => omitPeg Y P) ys l)
  prefixWord : (word (fun _ => omitPeg Y P) ys).map (renameEdge (liftPeg Y)) =
    high r (fun _ => P) xs
  fullWord : (word (fun _ => omitPeg Y P) (ys ++ [(j,omitPeg Y X)])).map
    (renameEdge (liftPeg Y)) = high r (fun _ => P) (xs ++ [(m,X)])

theorem Cut.upperHalf {m d : Fin (r+k)} {xs pre tail : List (Move (r+k) (i+4))}
    (cut : Cut i P X Y m d xs pre tail)
    (h : Half (i+1) P X m xs) (size : r = d.val+1) :
    ∃ (j : Fin k) (ys : List (Move k (i+3))), Inner i r P X Y m j xs ys := by
  have last := h.last
  have small := cut.below
  obtain ⟨j, index⟩ : ∃ j : Fin k, Fin.natAdd r j = m :=
    ⟨⟨m.val-r, by omega⟩, by simp [Fin.ext_iff]; omega⟩
  have safe := cut.safe
  rw [← size, high_append] at safe
  have origin : ∀ l : Fin k, (fun _ : Fin (r+k) => P) (Fin.natAdd r l) =
      liftPeg Y ((fun _ : Fin k => omitPeg Y P) l) :=
    fun _ => (lift_omit Y P cut.source.symm).symm
  obtain ⟨legal, lastStep⟩ := (legalPath_append ..).mp h.legal
  obtain ⟨ys, ly, align, moves, letters⟩ := projectMoves origin legal safe.parts.1
  have endStep := projectStep (j := j) align (by rw [index]; exact lastStep.1)
    cut.target.symm
  have lastRank : j.val+1 = k := by
    rw [← index] at last
    simp only [Fin.val_natAdd] at last
    omega
  have idle : ¬ Visits ys j := by
    rintro ⟨a, mem, eq⟩
    have mapped : liftMove r Y a ∈ xs.filter (fun a => decide (r ≤ a.1.val)) := by
      rw [← moves]
      exact List.mem_map.mpr ⟨a, mem, rfl⟩
    exact h.idle ⟨_, (List.mem_filter.mp mapped).1, by simp [liftMove, eq, index]⟩
  have full : (word (fun _ => omitPeg Y P) (ys ++ [(j,omitPeg Y X)])).map
      (renameEdge (liftPeg Y)) = high r (fun _ => P) (xs ++ [(m,X)]) := by
    have big : ¬ m.val < r := by omega
    rw [word_append, high_append, List.map_append, letters, word, List.map_cons,
      rename_edge, lift_omit Y X cut.target.symm, high, ite_eq_right big]
    have endPeg := align j
    rw [index] at endPeg
    rw [endPeg]
    rfl
  refine ⟨j, ys, ⟨lastRank, idle, (legalPath_append ..).mpr
    ⟨ly, endStep, trivial⟩, ?_⟩, index, moves, align, letters, full⟩
  intro V play sub
  have inner := cut.inner
  rw [← size, Nat.add_sub_cancel_left, ← full] at inner
  have bound := inner _ (play.map (liftPeg Y) (fun _ _ e => lift_inj Y e))
    (sub.map (renameEdge (liftPeg Y)))
  simpa only [List.length_map] using bound

theorem Inner.length {m : Fin (r+k)} {j : Fin k}
    {xs : List (Move (r+k) (i+4))} {ys : List (Move k (i+3))}
    (inner : Inner i r P X Y m j xs ys) :
    ys.length = (high r (fun _ => P) xs).length := by
  simpa only [List.length_map, length_word] using congrArg List.length inner.prefixWord

end Hanoi.Replay.FirstSplit
