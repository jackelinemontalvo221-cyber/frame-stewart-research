module

public import Insert
public import Coverage
public import HanoiPropagation

@[expose] public section

/-!
# The third interval of the midpoint theorem

The path in this file is the clipped all-moving path W, split just before
the first inner move. The star hypothesis concerns cuts of its prefix.
The cost bound, the individual move cap, and the inner cost needed for
the one-disk insertion are consequences, not extra hypotheses.
-/

namespace Hanoi.Replay.Third
open Essential Propagation Shortcut Parity

set_option autoImplicit false

variable {n p u k j : Nat}

private theorem paid {ms : List (Move n p)} {i : Fin n} (seen : Visits ms i) :
    0 < movesOf [i] ms := by
  obtain ⟨m, hm, eq⟩ := seen
  exact List.countP_pos_iff.mpr ⟨m, hm, by simp [eq]⟩

/-- One disk moving three or more times makes the usual twice-minus-singles
bound strict. -/
private theorem excess {ms : List (Move n p)} {i : Fin n} {ds : List (Fin n)}
    (uniq : ds.Nodup) (all : ∀ d, Visits ms d)
    (hit : i ∈ ds) (extra : 2 < movesOf [i] ms) :
    2 * ds.length < movesOf ds ms +
      (ds.filter (fun a => decide (movesOf [a] ms = 1))).length := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    have nd := (List.nodup_cons.mp uniq).2
    have base := Grosu.twice_minus_singles ms ds nd (fun a _ => all a)
    rw [movesOf_cons ms d ds uniq, List.length_cons]
    by_cases single : movesOf [d] ms = 1
    · rw [List.filter_cons_of_pos (by simpa using single), List.length_cons]
      have ne : i ≠ d := fun eq => by subst d; omega
      have := ih nd ((List.mem_cons.mp hit).resolve_left ne)
      omega
    · rw [List.filter_cons_of_neg (by simpa using single)]
      rcases List.mem_cons.mp hit with rfl | mem
      · omega
      · have := ih nd mem
        have pos := paid (all d)
        omega

/-- Every disk moves at most twice at third-interval cost. -/
theorem cap {c : Board n (j+3)} {ms : List (Move n (j+3))}
    (legal : LegalPath c ms) (all : ∀ i, Visits ms i)
    (cost : ms.length + IntervalBound.tri (j+2) ≤ 2*n) (i : Fin n) :
    movesOf [i] ms ≤ 2 := by
  apply Nat.le_of_not_gt
  intro extra
  have strict := excess (List.nodup_finRange _) all (List.mem_finRange i) extra
  have count := Grosu.singles_count n (j+2) c ms legal all
  have size : movesOf (List.finRange n) ms ≤ ms.length := List.countP_le_length
  rw [List.length_finRange] at strict
  omega

/-- A plan from the original lower interval supplies the required upper
bound for an optimal all-moving path on `j+3` pegs. -/
theorem levelCost {ms : List (Move n (j+3))}
    (optimal : ∀ (c : Board n (j+3)) (xs : List (Move n (j+3))),
      LegalPath c xs → (∀ i, Visits xs i) → ms.length ≤ xs.length)
    (lo : start j 3 ≤ n) (hi : n ≤ start j 4) :
    ms.length + IntervalBound.tri (j+2) ≤ 2*n := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le lo
  have upper : start j 4 = start j 3 + width j 3 := next_start j 3
  have pattern := (essential_level_three j e (by omega)).2
  obtain ⟨c, d, _, change, xs, legal, last, length⟩ := pattern ⟨0, by omega⟩
  have active : ∀ i, Visits xs i := by
    intro i
    apply Classical.byContradiction
    intro none
    have eq := run_stationary c i xs (fun m hm h => none ⟨m, hm, h⟩)
    rw [last] at eq
    exact change i eq.symm
  have le := optimal c xs legal active
  have size := (early_levels j).2.2.2.2.1
  omega

/-- The zero-based ranks below the inner group. -/
def oldRanks (u k : Nat) : List (Fin (u+k)) :=
  (List.finRange u).map (fun i => i.castAdd k)

private theorem oldSize : (oldRanks u k).length = u := by
  simp [oldRanks]

private theorem oldSorted : (oldRanks u k).Pairwise (· < ·) := by
  exact List.pairwise_map.mpr ((Grosu.ranks_sorted u).imp (fun h => h))

private theorem oldMem (i : Fin (u+k)) : i ∈ oldRanks u k ↔ i.val < u := by
  rw [oldRanks, List.mem_map]
  constructor
  · rintro ⟨a, _, rfl⟩
    exact a.isLt
  · intro h
    exact ⟨⟨i.val, h⟩, List.mem_finRange _, rfl⟩

private theorem splitCost (c : Board (u+k) p) (ms : List (Move (u+k) p)) :
    movesOf (oldRanks u k) ms + (high u c ms).length = ms.length := by
  rw [high_length]
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [movesOf, List.countP_cons, List.length_cons, oldMem] at ih ⊢
    by_cases h : m.1.val < u
    · simp [h, Nat.not_le_of_gt h]
      omega
    · simp [h, Nat.le_of_not_gt h]
      omega

/-- Two single-move disks ending on Y must have different initial pegs. -/
private theorem separate {c : Board n p} {ms : List (Move n p)}
    {a b : Fin n} {Y : Fin p}
    (legal : LegalPath c ms) (ab : a < b)
    (oneA : movesOf [a] ms = 1) (oneB : movesOf [b] ms = 1)
    (endA : run c ms a = Y) (endB : run c ms b = Y) : c a ≠ c b := by
  intro eq
  obtain ⟨L, T, R, split, early, late⟩ := Insert.once oneB
  subst ms
  have src : run c L b = c b :=
    run_stationary _ _ _ (fun m hm h => early ⟨m, hm, h⟩)
  have dst : T = Y := by
    rw [run_append, run, run_stationary _ _ _ (fun m hm h => late ⟨m, hm, h⟩)] at endB
    simpa [place] using endB
  have free := ((legalPath_append ..).mp legal).2.1.2 a ab
  change run c L a ≠ run c L b ∧ run c L a ≠ T at free
  rw [src, dst] at free
  have used : movesOf [a] L ≠ 0 := fun zero =>
    free.1 ((Grosu.stationary_of_zero a c L zero).trans eq)
  rw [movesOf_append] at oneA
  rw [run_append, Grosu.stationary_of_zero _ _ _ (by omega)] at endA
  exact free.2 endA

/-- Single-move old disks all ending on Y allow at most one saving for
each peg other than Y. -/
theorem outerCost {c : Board (u+k) p} {ms : List (Move (u+k) p)} {Y : Fin p}
    (legal : LegalPath c ms) (all : ∀ i, Visits ms i)
    (off : ∀ i : Fin (u+k), i.val < u → c i ≠ Y)
    (home : ∀ i : Fin (u+k), i.val < u → movesOf [i] ms = 1 → run c ms i = Y) :
    2*u + 1 ≤ movesOf (oldRanks u k) ms + p := by
  let single := fun i => decide (movesOf [i] ms = 1)
  let ds := (oldRanks u k).filter single
  have old (i) (h : i ∈ ds) : i.val < u := (oldMem i).mp (List.mem_filter.mp h).1
  have one (i) (h : i ∈ ds) : movesOf [i] ms = 1 :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have unique : (ds.map c).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (oldSorted.filter single)
    intro a b ha hb lt
    exact separate legal lt (one _ ha) (one _ hb)
      (home a (old _ ha) (one _ ha)) (home b (old _ hb) (one _ hb))
  have miss : Y ∉ ds.map c := by
    intro h
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp h
    exact off _ (old _ hi) eq
  have count := Grosu.distinct_count (Y :: ds.map c) (List.finRange p)
    (List.nodup_cons.mpr ⟨miss, unique⟩) (fun i _ => List.mem_finRange i)
  simp only [List.length_cons, List.length_map, List.length_finRange] at count
  have base : 2*(oldRanks u k).length ≤ movesOf (oldRanks u k) ms + ds.length :=
    Grosu.twice_minus_singles ms _ (oldSorted.imp Fin.ne_of_lt) (fun i _ => all i)
  rw [oldSize] at base
  omega

variable {Y : Fin (j+3)} {c : Board (u+k) (j+3)}
  {before post : List (Move (u+k) (j+3))}

private theorem beforePaid (s : Stage u Y c [] before post)
    (star : ∀ X, X ≠ Y → ∃ L R, before = L ++ R ∧
      ∀ i : Fin (u+k), i.val < u → run c L i ≠ X)
    {i : Fin (u+k)} (old : i.val < u) : 0 < movesOf [i] before := by
  apply paid
  obtain ⟨L, R, split, clear⟩ := star _ (s.initial i old)
  apply Classical.byContradiction
  intro idle
  rw [split] at idle
  exact (clear i old) (run_stationary _ _ _ (fun m hm h => idle ⟨m, List.mem_append_left _ hm, h⟩))

private theorem idleHome (s : Stage u Y c [] before post)
    {i : Fin (u+k)} (old : i.val < u) (idle : ¬ Visits post i) :
    run c before i = Y ∧ run c (before ++ post) i = Y := by
  have done : run c before i = Y := by
    apply Classical.byContradiction
    intro off
    have legal : LegalPath c (before ++ post) := s.legal
    exact s.cover _ off (locked i (Nat.le_of_lt old) _ _ ((legalPath_append ..).mp legal).2 idle)
  rw [run_append, run_stationary _ _ _ (fun m hm h => idle ⟨m, hm, h⟩)]
  exact ⟨done, done⟩

/-- The entire third-interval settlement argument. The stage supplies
all-move optimality, the initial locations, the old-only prefix, and the
inner peg conditions. In this interval the star is the only required
prefix observation. In particular no initial grouping hypothesis is used. -/
theorem settles (s : Stage u Y c [] before post)
    (star : ∀ X, X ≠ Y → ∃ L R, before = L ++ R ∧
      ∀ i : Fin (u+k), i.val < u → run c L i ≠ X)
    (lo : start j 3 ≤ u+k) (hi : u+k ≤ start j 4) :
    ∀ f : Fin (u+k), f.val < u → run c (before ++ post) f = Y := by
  have legal : LegalPath c (before ++ post) := s.legal
  have active : ∀ i, Visits (before ++ post) i := s.active
  have optimal : ∀ (b : Board (u+k) (j+3)) (xs : List (Move (u+k) (j+3))),
      LegalPath b xs → (∀ i, Visits xs i) → (before ++ post).length ≤ xs.length :=
    s.optimal
  have cost := levelCost optimal lo hi
  have capTwo := cap legal active cost
  have pre : ∀ i : Fin (u+k), i.val < u → 0 < movesOf [i] before :=
    fun i old => beforePaid s star old
  have singles : ∀ i : Fin (u+k), i.val < u → movesOf [i] (before ++ post) = 1 →
      run c (before ++ post) i = Y := by
    intro i old one
    have early := pre i old
    rw [movesOf_append] at one
    exact (idleHome s old (Insert.zero (by omega))).2
  have outer := outerCost legal active s.initial singles
  have highCost : (high u (run c before) post).length + IntervalBound.tri (j+1) ≤ 2*k := by
    have split := splitCost c (before ++ post)
    rw [high_append, List.length_append] at split
    rw [show j+2 = (j+1)+1 from rfl, IntervalBound.tri_succ] at cost
    omega
  have inner : ∀ i : Fin k, Visits post (Fin.natAdd u i) := by
    intro i
    rcases (visits_append ..).mp (active (Fin.natAdd u i)) with earlier | later
    · obtain ⟨m, mem, eq⟩ := earlier
      have rank := s.outer m mem
      rw [eq] at rank
      simp at rank
      omega
    · exact later
  have singlePost (i : Fin (u+k)) (old : i.val < u) (later : Visits post i) :
      movesOf [i] post = 1 := by
    have low := paid later
    have up := capTwo i
    have earlier := pre i old
    rw [movesOf_append] at up
    omega
  obtain ⟨r, le, above, choice⟩ := topRank u (fun i => run c before i ≠ Y)
  have onY : ∀ i : Fin (u+k), r ≤ i.val → i.val < u → run c before i = Y :=
    fun i ge old => Classical.byContradiction (above i ge old)
  have quiet := parkedFrom legal active optimal s.initial onY s.inner
  intro f of'
  apply Classical.byContradiction
  intro wrong
  have hitF : Visits post f := by
    apply Classical.byContradiction
    intro idle
    exact wrong (idleHome s of' idle).2
  have low : f.val < r := Nat.lt_of_not_ge (fun ge => quiet f ge of' hitF)
  rcases choice with zero | ⟨g, index, startOff⟩
  · omega
  have og : g.val < u := by omega
  have peak : Peak u Y (run c before) g :=
    ⟨og, startOff, fun i old off => by
      have nr : ¬ r ≤ i.val := fun ge => off (onY i ge old)
      omega⟩
  have hitG : Visits post g := by
    apply Classical.byContradiction
    intro idle
    exact startOff (idleHome s og idle).1
  have gOnce := singlePost g og hitG
  have fOnce := singlePost f of' hitF
  obtain ⟨L, R, split, enters⟩ := peakReturns (by omega) legal active optimal s.initial
    peak s.inner s.outer star s.cover
  have endG : run (run c before) post g = Y := by
    have pos : movesOf [g] L ≠ 0 := by
      intro no
      rw [Grosu.stationary_of_zero _ _ _ no] at enters
      exact startOff enters
    rw [split, movesOf_append] at gOnce
    rw [split, run_append, Grosu.stationary_of_zero _ _ _ (by omega)]
    exact enters
  rw [run_append] at wrong
  have fg : f < g := by
    have ne : f ≠ g := fun eq => wrong (eq.symm ▸ endG)
    omega
  exact wrong (Insert.physicalThirdSettles ((legalPath_append ..).mp legal).2
    inner s.inner highCost fg og startOff endG gOnce fOnce)

/-- Feed the star of the original inner moves directly into the theorem.
The original legal interval can start with arbitrary inner positions.
Only the outer positions have to agree with the clipped path. -/
theorem ofObserved {b : Board (u+k) (j+3)} {ms : List (Move (u+k) (j+3))}
    {S : Fin (j+3)}
    (s : Stage u Y c [] (Coverage.outer u ms) post)
    (legal : LegalPath b ms)
    (agree : ∀ i : Fin (u+k), i.val < u → c i = b i)
    (star : Coverage.Star (Coverage.read (high u b ms)) (Coverage.Others Y)
      S 0 (high u b ms).length)
    (lo : start j 3 ≤ u+k) (hi : u+k ≤ start j 4) :
    ∀ f : Fin (u+k), f.val < u → run c (Coverage.outer u ms ++ post) f = Y := by
  have pattern : Coverage.Pattern (Coverage.read (high u b ms)) (Coverage.Others Y)
      S 0 0 (high u b ms).length :=
    ⟨_, Nat.zero_le _, star, .nil _⟩
  obtain ⟨gap, bs, split, len, _, observed⟩ :=
    Coverage.project_pattern (by omega) legal agree pattern
  have nil := List.eq_nil_of_length_eq_zero len
  subst bs
  simp only [List.flatten_nil, List.append_nil] at split
  apply settles s _ lo hi
  rw [split]
  exact observed

end Hanoi.Replay.Third
