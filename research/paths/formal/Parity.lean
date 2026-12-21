module

public import Shortcut
public import HanoiReplayClip
public import HanoiGrosu

@[expose] public section

/-!
# Odd parity at equality in the tower count

Each block contains the actual moves in W between consecutive observation
times. The observations themselves are cuts, recorded by Shortcut.FullCuts.
Indices are zero-based. A disk of rank less than u is called outer.

The local argument uses only legality and the cuts. The final cost bound
also uses the free-endpoint minimality of W and the peg coverage of the
inner moves after the last block. No hypothesis says a disk must change
sides or move once in a block.
-/

namespace Hanoi.Replay.Parity
open Essential Shortcut

set_option autoImplicit false

variable {n p u : Nat} {Y : Fin p} {c : Board n p} {i g : Fin n}
  {ms : List (Move n p)} {bs : List (List (Move n p))}

/-- Each list is the interval between two observations, in time order.
Boards at a shared endpoint are identical on the two sides. -/
def FullBlocks (u : Nat) (Y : Fin p) :
    Board n p → List (List (Move n p)) → Prop
  | _, [] => True
  | b, block :: blocks =>
    FullCuts u Y b block ∧ FullBlocks u Y (run b block) blocks

private theorem paid (seen : Visits ms i) : 0 < movesOf [i] ms := by
  obtain ⟨a, ha, eq⟩ := seen
  exact List.countP_pos_iff.mpr ⟨a, ha, by simp [eq]⟩

/-- A single move in a full block switches between Y and its complement.
If both endpoints were outside Y, a cut clearing that pair would need
a move of i on each side. -/
theorem single_switch (old : i.val < u) (legal : LegalPath c ms)
    (cuts : FullCuts u Y c ms) (one : movesOf [i] ms = 1) :
    run c ms i = Y ↔ c i ≠ Y := by
  have seen : Visits ms i := by
    obtain ⟨a, ha, hi⟩ := List.countP_pos_iff.mp (show 0 < movesOf [i] ms by omega)
    exact ⟨a, ha, by simpa using hi⟩
  have ne := Grosu.single_changes c ms legal i seen one
  refine ⟨fun finish start => ne (start.trans finish.symm), ?_⟩
  intro start
  apply Classical.byContradiction
  intro finish
  obtain ⟨L, R, split, free⟩ := cuts _ _ start finish ne
  obtain ⟨left, right⟩ := free i old
  have l : movesOf [i] L ≠ 0 := fun h => left (Grosu.stationary_of_zero _ _ _ h)
  rw [split, run_append] at right
  have r : movesOf [i] R ≠ 0 := fun h => right (Grosu.stationary_of_zero _ _ _ h).symm
  rw [split, movesOf_append] at one
  omega

/-- The side after all blocks, assuming one move in each. -/
theorem side (old : i.val < u) (legal : LegalPath c bs.flatten)
    (cuts : FullBlocks u Y c bs) (one : ∀ ms ∈ bs, movesOf [i] ms = 1) :
    run c bs.flatten i = Y ↔
      (c i = Y ∧ bs.length % 2 = 0) ∨ (c i ≠ Y ∧ bs.length % 2 = 1) := by
  induction bs generalizing c with
  | nil => simp [run]
  | cons a bs ih =>
    rw [List.flatten_cons, legalPath_append] at legal
    have flip := single_switch old legal.1 cuts.1 (one a List.mem_cons_self)
    have tail := ih legal.2 cuts.2 (fun b hb => one b (List.mem_cons_of_mem _ hb))
    rw [List.flatten_cons, run_append, tail, List.length_cons]
    by_cases h : c i = Y
    · have no : run c a i ≠ Y := fun e => flip.mp e h
      simp [h, no]
      omega
    · simp [h, flip.mpr h]
      omega

theorem block_cost (seen : ∀ ms ∈ bs, Visits ms i) :
    bs.length ≤ movesOf [i] bs.flatten := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons a bs ih =>
    have head := paid (seen a List.mem_cons_self)
    have tail := ih fun b hb => seen b (List.mem_cons_of_mem _ hb)
    rw [List.length_cons, List.flatten_cons, movesOf_append]
    omega

theorem once_each (seen : ∀ ms ∈ bs, Visits ms i)
    (budget : movesOf [i] bs.flatten ≤ bs.length) :
    ∀ ms ∈ bs, movesOf [i] ms = 1 := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    have head := paid (seen a List.mem_cons_self)
    have rest : ∀ b ∈ bs, Visits b i := fun b hb => seen b (List.mem_cons_of_mem _ hb)
    have tail := block_cost rest
    rw [List.length_cons, List.flatten_cons, movesOf_append] at budget
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact ih rest (by omega) b hb

/-- The gap covers any moves after the tower bottom enters Y and before
the end of the initial star. With only one unit per block there can be
no move of i in this gap. -/
theorem odd_cost {gap : List (Move n p)}
    (old : i.val < u) (legal : LegalPath c (gap ++ bs.flatten))
    (cuts : FullBlocks u Y (run c gap) bs) (seen : ∀ ms ∈ bs, Visits ms i)
    (start : c i ≠ Y) (finish : run c (gap ++ bs.flatten) i ≠ Y)
    (odd : bs.length % 2 = 1) :
    bs.length < movesOf [i] (gap ++ bs.flatten) := by
  apply Nat.lt_of_not_ge
  intro cheap
  rw [movesOf_append] at cheap
  have cost := block_cost seen
  have fixed := Grosu.stationary_of_zero i c gap (by omega)
  have alternate := side old ((legalPath_append ..).mp legal).2 cuts (once_each seen (by omega))
  rw [run_append] at finish
  exact finish (alternate.mpr (.inr ⟨by rw [fixed]; exact start, odd⟩))

/-- The input from the all-active path argument. W is the concatenation
of before, middle and post. Only outer disks move during middle.
The inner moves in post use every peg except Y. -/
structure Stage (u : Nat) (Y : Fin p) (c : Board n p)
    (before middle post : List (Move n p)) : Prop where
  legal : LegalPath c (before ++ middle ++ post)
  active : ∀ i, Visits (before ++ middle ++ post) i
  optimal : ∀ (b : Board n p) (zs : List (Move n p)), LegalPath b zs →
    (∀ i, Visits zs i) → (before ++ middle ++ post).length ≤ zs.length
  initial : ∀ i : Fin n, i.val < u → c i ≠ Y
  outer : ∀ a ∈ middle, a.1.val < u
  inner : Avoids Y (high u (run (run c before) middle) post)
  cover : ∀ X, X ≠ Y → ¬ Avoids X (high u (run (run c before) middle) post)

variable {before tail post : List (Move n p)}

theorem Stage.skip (s : Stage u Y c before (ms ++ tail) post) :
    Stage u Y c (before ++ ms) tail post := by
  exact {
    legal := by simpa only [List.append_assoc] using s.legal
    active := by simpa only [List.append_assoc] using s.active
    optimal := by simpa only [List.append_assoc] using s.optimal
    initial := s.initial
    outer := fun a ha => s.outer a (List.mem_append_right _ ha)
    inner := by simpa only [run_append] using s.inner
    cover := by simpa only [run_append] using s.cover
  }

private theorem no_inner (b : Board n p) (low : ∀ a ∈ ms, a.1.val < u) :
    high u b ms = [] := by
  apply high_idle
  rintro i hi ⟨a, ha, eq⟩
  have := low a ha
  omega

/-- If g is still away from Y after the whole middle part, then in its
first full block every disk at most g has to move. The top old disk away
from Y enters Y by the end of the block, forcing smaller disks on Y aside.
Those starting off Y are forced by the cuts. -/
theorem forced_head (hp : 3 ≤ p) (s : Stage u Y c before (ms ++ tail) post)
    (cuts : FullCuts u Y (run c before) ms)
    (old : g.val < u) (off : run (run c before) (ms ++ tail) g ≠ Y) :
    ∀ i, i ≤ g → Visits ms i := by
  obtain ⟨r, le, above, choice⟩ := topRank u (fun i => run c before i ≠ Y)
  have onY : ∀ i : Fin n, r ≤ i.val → i.val < u → run c before i = Y :=
    fun i lo hi => Classical.byContradiction (above i lo hi)
  have safe : Avoids Y (high u (run c before) ((ms ++ tail) ++ post)) := by
    rw [high_append, no_inner _ s.outer, List.nil_append]
    exact s.inner
  have quiet := parkedFrom (before := before) (rest := (ms ++ tail) ++ post)
    (by simpa only [List.append_assoc] using s.legal)
    (by simpa only [List.append_assoc] using s.active)
    (by simpa only [List.append_assoc] using s.optimal) s.initial onY safe
  have below : g.val < r := by
    apply Nat.lt_of_not_ge
    intro ge
    have fixed := run_stationary (run c before) g (ms ++ tail)
      (fun a ha e => quiet g ge old ⟨a, List.mem_append_left _ ha, e⟩)
    exact off (fixed.trans (onY g ge old))
  rcases choice with zero | ⟨b, eq, away⟩
  · omega
  have peak : Peak u Y (run c before) b :=
    ⟨by omega, away, fun i hi out => by
      have nr : ¬ r ≤ i.val := fun h => out (onY i h hi)
      omega⟩
  have small : ∀ a ∈ ms, a.1 ≤ b := by
    intro a ha
    have low := s.outer a (List.mem_append_left _ ha)
    have nr : ¬ r ≤ a.1.val := fun h =>
      quiet a.1 h low ⟨a, List.mem_append_left _ (List.mem_append_left _ ha), rfl⟩
    omega
  have covers : ∀ X, X ≠ Y →
      ¬ Avoids X (high u (run (run c before) ms) (tail ++ post)) := by
    rw [high_append, no_inner _ s.skip.outer, List.nil_append]
    simpa only [run_append] using s.cover
  have enter := forcedEntry (before := before) (after := tail ++ post) hp
    (by simpa only [List.append_assoc] using s.legal)
    (by simpa only [List.append_assoc] using s.active)
    (by simpa only [List.append_assoc] using s.optimal) peak small cuts covers
  intro i hi
  apply Classical.byContradiction
  intro idle
  by_cases here : run c before i = Y
  · have ne : i ≠ b := fun e => away (e ▸ here)
    have clear : run c before b ≠ run c before i := by rw [here]; exact away
    have legal := ((legalPath_append ..).mp ((legalPath_append ..).mp s.legal).1).2
    have first := ((legalPath_append ..).mp legal).1
    have no := ((barrier i b (by omega) _ _ first idle).2 clear).finish
    exact no (enter.trans here.symm)
  · obtain ⟨Z, zx, zy⟩ := spare_peg hp (run c before i) Y
    obtain ⟨L, R, split, free⟩ := cuts _ Z here zy zx.symm
    have no := (free i (by omega)).1
    rw [split] at idle
    exact no (run_stationary _ i L (fun a ha e => idle ⟨a, List.mem_append_left _ ha, e⟩))

theorem forced_every (hp : 3 ≤ p) (s : Stage u Y c before bs.flatten post)
    (cuts : FullBlocks u Y (run c before) bs)
    (old : g.val < u) (off : run (run c before) bs.flatten g ≠ Y) :
    ∀ i, i ≤ g → ∀ ms ∈ bs, Visits ms i := by
  induction bs generalizing before with
  | nil => simp
  | cons block rest ih =>
    rw [List.flatten_cons] at s off
    intro i hi a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact forced_head hp s cuts.1 old off i hi
    · apply ih s.skip (by rw [run_append]; exact cuts.2) _ i hi a ha
      simpa only [run_append] using off

private theorem total (ds : List (Fin n)) (nd : ds.Nodup) (m : Nat)
    (unit : ∀ i ∈ ds, m ≤ movesOf [i] ms)
    (extra : m < movesOf [g] ms) :
    ds.length * m ≤ movesOf ds ms ∧ (g ∈ ds → ds.length * m < movesOf ds ms) := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have head := unit a List.mem_cons_self
    have tail := ih (List.nodup_cons.mp nd).2 (fun i hi => unit i (List.mem_cons_of_mem _ hi))
    rw [movesOf_cons ms a ds nd, List.length_cons, Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    intro hit
    rcases List.mem_cons.mp hit with rfl | h
    · omega
    · have := tail.2 h
      omega

/-- A strict bound for the final equality argument. Disk d moves onto Y,
followed by an arbitrary gap and then the complete blocks. If g < d is
still away from Y at H, all disks in ds must pay for every block and g
must pay at least one additional move. In the tower application ds lists
the disks of one-based labels 1 through g.val + 1, without repetition. -/
theorem strict_cost {pre gap : List (Move n p)} {d : Fin n}
    (hp : 3 ≤ p) (s : Stage u Y c (pre ++ (d, Y) :: gap) bs.flatten post)
    (cuts : FullBlocks u Y (run c (pre ++ (d, Y) :: gap)) bs)
    (old : g.val < u) (lt : g < d)
    (off : run (run c (pre ++ (d, Y) :: gap)) bs.flatten g ≠ Y)
    (odd : bs.length % 2 = 1)
    (ds : List (Fin n)) (nd : ds.Nodup) (hit : g ∈ ds) (small : ∀ i ∈ ds, i ≤ g) :
    ds.length * bs.length < movesOf ds (gap ++ bs.flatten) := by
  have seen := forced_every hp s cuts old off
  have leg : LegalPath (run c pre) ((d, Y) :: (gap ++ bs.flatten)) := by
    have valid := ((legalPath_append ..).mp s.legal).1
    rw [List.append_assoc, List.cons_append] at valid
    exact ((legalPath_append ..).mp valid).2
  have start : place (run c pre) d Y g ≠ Y := by
    have atMove : run c pre g ≠ Y := (leg.1.2 g lt).2
    simpa [place, Fin.ne_of_lt lt] using atMove
  have cost : bs.length < movesOf [g] (gap ++ bs.flatten) := by
    apply odd_cost old leg.2 _ (seen g (Fin.le_refl _)) start _ odd
    · simpa only [run_append, run] using cuts
    · simpa only [run_append, run] using off
  have low : ∀ i ∈ ds, bs.length ≤ movesOf [i] (gap ++ bs.flatten) := by
    intro i hi
    rw [movesOf_append]
    exact Nat.le_trans (block_cost (seen i (small i hi))) (Nat.le_add_left ..)
  exact (total ds nd _ low cost).2 hit

/-- For level ell at least four, the number of complete blocks is odd. -/
theorem odd_blocks {ell : Nat} (level : 4 ≤ ell)
    (size : bs.length = 2 ^ (ell - 3) - 1) : bs.length % 2 = 1 := by
  have pos : 0 < 2 ^ (ell - 4) := Nat.two_pow_pos _
  rw [show ell - 3 = (ell - 4) + 1 by omega, Nat.pow_succ] at size
  omega

end Hanoi.Replay.Parity
