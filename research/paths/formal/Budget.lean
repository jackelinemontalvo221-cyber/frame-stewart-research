module

public import Parity
public import HanoiAllExact

@[expose] public section

/-!
# The two tower charges and the total cost

Disk ranks are zero-based. The group numbered j in the paper has index
j - 3 here, as in Propagation. The parameter t is the level minus three.
There are 2^t - 1 complete blocks after the star.

The initial columns are input data. We require them to partition the outer
disks except their largest, have the stated size ranges, and admit peg
relabelings. We do not assume that they stay on the permitted pegs, that
they ever become whole again, or that the costs add up to equality.
-/

namespace Hanoi.Replay.Budget
open Essential Shortcut Parity Propagation

set_option autoImplicit false

variable {n p u t : Nat} {Y : Fin p} {c : Board n p}
  {before ms post : List (Move n p)} {bs : List (List (Move n p))}
  {ds : List (Fin n)} {d g : Fin n}

/-- The total number of moves charged to a list of distinct disks. -/
private theorem sum_moves (xs : List (Move n p)) (uniq : ds.Nodup) :
    (ds.map (fun i => movesOf [i] xs)).sum = movesOf ds xs := by
  induction ds with
  | nil => simp [movesOf]
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, movesOf_cons xs a rest uniq,
      ih (List.nodup_cons.mp uniq).2]

private theorem replay_length {q : Nat} {ys : List (Move ds.length q)}
    (uniq : ds.Nodup) (counts : ∀ i, movesOf [i] ys = movesOf [ds.get i] ms) :
    ys.length = movesOf ds ms := by
  have all : movesOf (List.finRange ds.length) ys = ys.length := by simp [movesOf]
  have back : (List.finRange ds.length).map ds.get = ds := by
    apply List.ext_getElem
    · simp
    · intro i h k
      simp
  rw [← all, ← sum_moves ys (List.nodup_finRange ds.length), ← sum_moves ms uniq]
  have eq := congrArg (fun xs : List (Fin n) => (xs.map (fun i => movesOf [i] ms)).sum) back
  simpa only [List.map_map, Function.comp_def, counts] using eq

/-- A visit to the bottom of a projected tower is charged from either
endpoint. The factor two avoids any rounding convention for half-costs. -/
private theorem endpoint {k j : Nat} {b : Board k (j+3)} {xs : List (Move k (j+3))}
    (pos : 0 < k) (legal : LegalPath b xs)
    (hit : ∀ i : Fin k, i.val + 1 = k → Visits xs i)
    (P : Fin (j+3)) (tower : (∀ i, b i = P) ∨ (∀ i, run b xs i = P)) :
    frameStewart (j+3) k + 1 ≤ 2 * xs.length := by
  obtain ⟨v, rfl⟩ : ∃ v, k = v + 1 := ⟨k-1, by omega⟩
  have lower := tower_lower j (v+1)
  rw [frameStewart_distance] at lower
  have last := hit (Fin.last v) rfl
  rcases tower with init | final
  · have ready : Reach (run b [] ∘ id) (fun _ => P) 0 := by
      rw [show run b [] ∘ id = fun _ => P from funext init]
      exact Reach.refl _
    simpa using tower_at_visit id (fun _ _ h => h) b [] xs legal last P ready lower
  · have ready : Reach (run b xs ∘ id) (fun _ => P) 0 := by
      rw [show run b xs ∘ id = fun _ => P from funext final]
      exact Reach.refl _
    simpa using tower_at_visit id (fun _ _ h => h) b xs [] (by simpa using legal)
      (by simpa using last) P ready lower

/-- An arbitrary ordered set of disks may use a smaller set of pegs.
The replay preserves the exact list cost of the selected disks. -/
theorem half_cost {j : Nat} {S : Fin p → Prop} {f : Fin p → Fin (j+3)}
    (order : ds.Pairwise (· < ·)) (bottom : d ∈ ds) (top : ∀ i ∈ ds, i ≤ d)
    (legal : LegalPath c ms) (moved : Visits ms d)
    (inj : ∀ a b, S a → S b → f a = f b → a = b)
    (uses : Throughout (fun b => ∀ i ∈ ds, S (b i)) c ms)
    (P : Fin p) (tower : (∀ i ∈ ds, c i = P) ∨ (∀ i ∈ ds, run c ms i = P)) :
    frameStewart (j+3) ds.length + 1 ≤ 2 * movesOf ds ms := by
  have valid := uses.mono (B := fun b => ∀ i, S (b (ds.get i)))
    (fun _ h i => h _ (List.get_mem _ i))
  obtain ⟨ys, leg, eq, _, counts⟩ := replay_counts ds.get (order_get ds order) S f inj c ms legal valid
  have uniq : ds.Nodup := order.imp (fun h => Fin.ne_of_lt h)
  rw [← replay_length uniq counts]
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp bottom
  apply endpoint (by have := a.isLt; omega) leg _ (f P)
  · rcases tower with init | final
    · exact .inl (fun i => congrArg f (init _ (List.get_mem _ i)))
    · rw [eq]
      exact .inr (fun i => congrArg f (final _ (List.get_mem _ i)))
  · intro i last
    have eqd : ds.get i = d := by
      by_cases e : a = i
      · exact e ▸ ha
      · have lt := order_get ds order a i (by omega)
        have le := top _ (List.get_mem ds i)
        omega
    obtain ⟨b, hb, bd⟩ := moved
    have pos : 0 < movesOf [i] ys := by
      rw [counts, eqd]
      exact List.countP_pos_iff.mpr ⟨b, hb, by simp [bd]⟩
    obtain ⟨m, hm, md⟩ := List.countP_pos_iff.mp pos
    exact ⟨m, hm, by simpa using md⟩

/-- A supporting line to the exact Frame–Stewart cost on the cell of
the initial column. At w = r - 1 the smaller tower has a single disk. -/
theorem price_drop {r w j : Nat}
    (lo : start j (t+1) ≤ r) (hi : r ≤ start j (t+2)) (fits : w ≤ r) :
    frameStewart (j+3) r ≤ frameStewart (j+3) (r-w) + 2 * (w * 2^t) := by
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le lo
  rw [next_start j (t+1)] at hi
  have plan := cell_plan j (t+1) e (by omega)
  have upper := (frameStewart_spec j r).2 _ (he.symm ▸ plan)
  have lower := plan_support j (t+1) (frameStewart_spec j (r-w)).1
  have h := Nat.add_le_add_right lower (2^(t+1)*w)
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel fits] at h
  have mul : 2^(t+1) * w = 2 * (w * 2^t) := by rw [Nat.pow_succ]; ac_rfl
  rw [Nat.add_assoc, mul] at h
  have part : 2^(t+1)*r = 2^(t+1)*start j (t+1) + 2^(t+1)*e :=
    by rw [← Nat.mul_add, ← he]
  unfold cost at upper
  omega

private theorem one_price (j : Nat) : frameStewart (j+3) 1 ≤ 1 := by
  have plan := cell_plan j 1 0 (Nat.zero_le _)
  obtain ⟨a, b, _⟩ := early_levels j
  simpa [cost, a, b] using (frameStewart_spec j _).2 _ plan

/-- The portion up to H consists of the star prefix before followed by
the complete blocks. Post begins with H. The lower bound on the number
of inner disks is used for the exact all-active path formula. -/
structure CostWindow (u t : Nat) (Y : Fin p) (c : Board n p) (before : List (Move n p))
    (bs : List (List (Move n p))) (post : List (Move n p)) : Prop where
  pegs : 4 ≤ p
  large : u + (p-2) ≤ n
  stage : Parity.Stage u Y c before bs.flatten post
  oldBefore : ∀ m ∈ before, m.1.val < u
  star : ∀ X, X ≠ Y → ∃ L R, before = L ++ R ∧
    ∀ i : Fin n, i.val < u → run c L i ≠ X
  cuts : FullBlocks u Y (run c before) bs
  level : 1 ≤ t
  size : bs.length + 1 = 2^t

/-- Each initial column specifies its peg, its bottom disk, the list in
increasing order, and the number of available pegs in excess of three. -/
structure Column (n p : Nat) where
  peg : Fin p
  bottom : Fin n
  disks : List (Fin n)
  index : Nat

noncomputable def Column.price (a : Column n p) :=
  frameStewart (a.index+3) a.disks.length

/-- The peg condition is on the *initial* board alone. For each disk in
the column we allow Y and all initial pegs of outer disks at least as
large. These pegs fit into index + 3 distinct labels. -/
structure Column.Valid (a : Column n p) (u t : Nat) (Y : Fin p) (c : Board n p) : Prop where
  sorted : a.disks.Pairwise (· < ·)
  bottom : a.bottom ∈ a.disks
  greatest : ∀ i ∈ a.disks, i ≤ a.bottom
  old : ∀ i ∈ a.disks, i.val < u
  onPeg : ∀ i ∈ a.disks, c i = a.peg
  lo : start a.index (t+1) ≤ a.disks.length
  hi : a.disks.length ≤ start a.index (t+2)
  room : ∃ (S : Fin p → Prop) (f : Fin p → Fin (a.index+3)), S Y ∧
    (∀ i ∈ a.disks, ∀ j : Fin n, i ≤ j → j.val < u → S (c j)) ∧
    (∀ X Z, S X → S Z → f X = f Z → X = Z)

variable {a : Column n p}

private theorem at_begin {P : Board n p → Prop} (h : Throughout P c ms) : P c := by
  cases ms with
  | nil => exact h
  | cons _ _ => exact h.1

private theorem first_part {P : Board n p → Prop} {xs ys : List (Move n p)}
    (h : Throughout P c (xs ++ ys)) : Throughout P c xs := by
  induction xs generalizing c with
  | nil => exact at_begin h
  | cons _ _ ih => exact ⟨h.1, ih h.2⟩

theorem CostWindow.old (w : CostWindow u t Y c before bs post) :
    ∀ m ∈ before ++ bs.flatten, m.1.val < u := by
  intro m hm
  exact (List.mem_append.mp hm).elim (w.oldBefore m) (w.stage.outer m)

theorem CostWindow.moves (w : CostWindow u t Y c before bs post) (old : d.val < u) :
    Visits before d := by
  obtain ⟨L, R, split, free⟩ := w.star _ (w.stage.initial d old)
  rw [split]
  apply Classical.byContradiction
  intro idle
  exact free d old (run_stationary _ d L (fun m hm e => idle ⟨m, List.mem_append_left _ hm, e⟩))

/-- The maximum visitor lemma turns the static peg condition into a
restriction on every actual board before H. -/
theorem Column.Valid.uses (valid : a.Valid u t Y c) (w : CostWindow u t Y c before bs post)
    {S : Fin p → Prop} (y : S Y)
    (allowed : ∀ i ∈ a.disks, ∀ j : Fin n, i ≤ j → j.val < u → S (c j)) :
    Throughout (fun b => ∀ i ∈ a.disks, S (b i)) c (before ++ bs.flatten) := by
  apply throughout_of_prefixes
  intro L R eq i hi
  let X := run c L i
  apply Classical.byContradiction
  intro bad
  change ¬ S X at bad
  have ne : X ≠ Y := fun h => bad (h.symm ▸ y)
  have used : ¬ Avoids X (high u (run c (before ++ bs.flatten)) post) := by
    rw [run_append]
    exact w.stage.cover X ne
  have no : ∀ j : Fin n, i.val ≤ j.val → j.val < u → c j ≠ X :=
    fun j ij old e => bad (e ▸ allowed i hi j ij old)
  have away := Visitor.no_heavier_visitors w.stage.legal w.stage.active w.stage.optimal
    w.old no used
  rw [eq] at away
  exact at_begin (throughout_suffix _ _ _ _ away) i (Nat.le_refl _) (valid.old i hi) rfl

/-- Lower and upper portions of an arbitrary list, split at the old
peak g. The lists need not be intervals of ranks. -/
def low (g : Fin n) (ds : List (Fin n)) := ds.filter (fun i => decide (i ≤ g))
def highPart (g : Fin n) (ds : List (Fin n)) := ds.filter (fun i => decide (g < i))

private theorem sizes (g : Fin n) (ds : List (Fin n)) :
    (low g ds).length + (highPart g ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    by_cases h : i ≤ g
    · have no : ¬ g < i := by omega
      simp [low, highPart, h, no] at ih ⊢
      omega
    · have gt : g < i := by omega
      simp [low, highPart, h, gt] at ih ⊢
      omega

private theorem costs (g : Fin n) (ds : List (Fin n)) (xs : List (Move n p)) :
    movesOf (low g ds) xs + movesOf (highPart g ds) xs = movesOf ds xs := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    by_cases mem : m.1 ∈ ds
    · by_cases h : m.1 ≤ g
      · have no : ¬ g < m.1 := by omega
        simp [low, highPart, movesOf, mem, h, no] at ih ⊢
        omega
      · have gt : g < m.1 := by omega
        simp [low, highPart, movesOf, mem, h, gt] at ih ⊢
        omega
    · simp [low, highPart, movesOf, mem] at ih ⊢
      omega

private theorem pay_each (k : Nat) (nd : ds.Nodup) (unit : ∀ i ∈ ds, k ≤ movesOf [i] ms) :
    ds.length * k ≤ movesOf ds ms := by
  induction ds with
  | nil => simp
  | cons i ds ih =>
    have h := unit i List.mem_cons_self
    have rest := ih (List.nodup_cons.mp nd).2 (fun j hj => unit j (List.mem_cons_of_mem i hj))
    rw [List.length_cons, Nat.succ_mul, movesOf_cons ms i ds nd]
    omega

theorem CostWindow.odd (w : CostWindow u t Y c before bs post) : bs.length % 2 = 1 := by
  apply odd_blocks (ell := t+3)
  · have := w.level
    omega
  · rw [Nat.add_sub_cancel]
    have := w.size
    omega

private theorem low_nodup (g : Fin n) (order : ds.Pairwise (· < ·)) :
    (low g ds).Nodup :=
  (order.filter _).imp (fun h => Fin.ne_of_lt h)

private theorem low_le {i : Fin n} (mem : i ∈ low g ds) : i ≤ g :=
  of_decide_eq_true (List.mem_filter.mp mem).2

theorem CostWindow.low_paid (w : CostWindow u t Y c before bs post)
    (peak : Peak u Y (run c (before ++ bs.flatten)) g) (order : ds.Pairwise (· < ·))
    (gap : List (Move n p)) :
    (low g ds).length * bs.length ≤ movesOf (low g ds) (gap ++ bs.flatten) := by
  rw [run_append] at peak
  have force := forced_every (Nat.le_trans (by decide : 3 ≤ 4) w.pegs)
    w.stage w.cuts peak.1 peak.2.1
  rw [movesOf_append]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  exact pay_each _ (low_nodup _ order) (fun i hi => block_cost (force i (low_le hi)))

/-- A tower with every disk at most g has no nonempty upper portion.
The first half-cost and the block charges already give strictness. -/
private theorem all_low {r f x z m : Nat}
    (pos : 0 < r) (first : f + 1 ≤ 2*x) (price : f ≤ 1 + 2*((r-1)*2^t))
    (paid : r*m ≤ z) (size : m+1 = 2^t) :
    f < x + z + r := by
  rw [← size, Nat.mul_add, Nat.mul_one] at price
  have eq : (r-1)*m + m = r*m := by rw [← Nat.succ_mul, show (r-1).succ = r by omega]
  omega

private theorem first_charge {S : Fin p → Prop} {f : Fin p → Fin (a.index+3)}
    (v : a.Valid u t Y c) (inj : ∀ X Z, S X → S Z → f X = f Z → X = Z)
    (legal : LegalPath c ms) (moved : Visits ms a.bottom)
    (uses : Throughout (fun b => ∀ i ∈ a.disks, S (b i)) c ms) :
    a.price + 1 ≤ 2 * movesOf a.disks ms :=
  half_cost v.sorted v.bottom v.greatest legal moved inj uses a.peg (.inl v.onPeg)

private theorem last_charge {b : Board n p} {S : Fin p → Prop}
    {f : Fin p → Fin (a.index+3)}
    (v : a.Valid u t Y c) (inj : ∀ X Z, S X → S Z → f X = f Z → X = Z)
    (legal : LegalPath b ms) (moved : Visits ms a.bottom)
    (uses : Throughout (fun b => ∀ i ∈ a.disks, S (b i)) b ms)
    (peak : Peak u Y (run b ms) g) (lt : g < a.bottom) :
    frameStewart (a.index+3) (highPart g a.disks).length + 1 ≤
      2 * movesOf (highPart g a.disks) ms := by
  have sub : ∀ i ∈ highPart g a.disks, i ∈ a.disks := fun _ h => (List.mem_filter.mp h).1
  have hit : a.bottom ∈ highPart g a.disks := List.mem_filter.mpr ⟨v.bottom, decide_eq_true lt⟩
  apply half_cost (v.sorted.filter _) hit (fun i hi => v.greatest i (sub i hi))
    legal moved inj (uses.mono (fun _ h i hi => h i (sub i hi))) Y
  right
  intro i hi
  have gt : g < i := of_decide_eq_true (List.mem_filter.mp hi).2
  apply Classical.byContradiction
  intro off
  have := peak.2.2 i (v.old _ (sub i hi)) off
  omega

private theorem two_charges {f h x y z r m : Nat}
    (first : f+1 ≤ 2*x) (last : h+1 ≤ 2*(y+1))
    (price : f ≤ h + 2*(r*2^t)) (paid : r*m ≤ z) (size : m+1 = 2^t) :
    f ≤ x+(z+y)+r ∧ (h+1 ≤ 2*y ∨ r*m < z → f < x+(z+y)+r) := by
  rw [← size, Nat.mul_add, Nat.mul_one] at price
  omega

/-- Each tower pays at least its full transfer cost minus the number of
its disks at most g. The tower containing g pays strictly more.
If the bottom moves again, the endpoint charges are disjoint. If it does
not, parity supplies the extra move in the low portion of the tower. -/
theorem column_cost (w : CostWindow u t Y c before bs post)
    (peak : Peak u Y (run c (before ++ bs.flatten)) g) (v : a.Valid u t Y c) :
    a.price ≤ movesOf a.disks (before ++ bs.flatten) + (low g a.disks).length ∧
    (g ∈ a.disks →
      a.price < movesOf a.disks (before ++ bs.flatten) + (low g a.disks).length) := by
  obtain ⟨S, f, sy, allowed, inj⟩ := v.room
  have uses := v.uses w sy allowed
  obtain ⟨pre, Z, gap, rfl, _⟩ := first_disk_move a.bottom before (w.moves (v.old _ v.bottom))
  let first := pre ++ [(a.bottom,Z)]
  let later := gap ++ bs.flatten
  have split : pre ++ (a.bottom,Z) :: gap ++ bs.flatten = first ++ later := by
    simp [first, later]
  have leg := ((legalPath_append ..).mp w.stage.legal).1
  have paid := w.low_paid peak v.sorted gap
  rw [split] at leg uses peak ⊢
  have left := first_charge v inj ((legalPath_append ..).mp leg).1
    ⟨(a.bottom,Z), List.mem_append_right _ List.mem_cons_self, rfl⟩ (first_part uses)
  rw [movesOf_append, ← costs g a.disks later]
  by_cases le : a.bottom ≤ g
  · have same : low g a.disks = a.disks :=
      List.filter_eq_self.mpr (fun i hi => decide_eq_true (Fin.le_trans (v.greatest i hi) le))
    have pos : 0 < a.disks.length := by
      obtain ⟨i, _⟩ := List.mem_iff_get.mp v.bottom
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have drop := price_drop (w := a.disks.length-1) v.lo v.hi (Nat.sub_le _ _)
    rw [show a.disks.length - (a.disks.length - 1) = 1 by omega] at drop
    have bound : a.price ≤ 1 + 2*((a.disks.length-1)*2^t) :=
      Nat.le_trans drop (Nat.add_le_add_right (one_price a.index) _)
    rw [same] at paid ⊢
    have gt := all_low pos left bound paid w.size
    change a.price < movesOf a.disks first + movesOf a.disks later + a.disks.length at gt
    omega
  have lt : g < a.bottom := by omega
  have len := sizes g a.disks
  have drop := price_drop (w := (low g a.disks).length) v.lo v.hi (by omega)
  rw [show a.disks.length - (low g a.disks).length =
    (highPart g a.disks).length by omega] at drop
  have join : first ++ later = pre ++ (a.bottom,Z) :: later := by simp [first]
  have right : frameStewart (a.index+3) (highPart g a.disks).length + 1 ≤
      2 * (movesOf (highPart g a.disks) later + 1) := by
    rw [join] at leg uses peak
    rw [run_append] at peak
    have paidBack := last_charge v inj ((legalPath_append ..).mp leg).2
      ⟨(a.bottom,Z), List.mem_cons_self, rfl⟩
      (throughout_suffix _ _ _ _ uses) peak lt
    have hit : a.bottom ∈ highPart g a.disks :=
      List.mem_filter.mpr ⟨v.bottom, decide_eq_true lt⟩
    simpa [movesOf, hit] using paidBack
  have both := two_charges left right drop paid w.size
  refine ⟨both.1, ?_⟩
  intro contains
  apply both.2
  rw [run_append] at peak
  by_cases again : Visits later a.bottom
  · exact .inl (last_charge v inj ((legalPath_append ..).mp leg).2 again
      (throughout_suffix _ _ _ _ uses) peak lt)
  · right
    have parked : run (run c first) later a.bottom = Y := by
      apply Classical.byContradiction
      intro away
      exact (Nat.not_le_of_gt lt) (peak.2.2 a.bottom (v.old _ v.bottom) away)
    rw [run_stationary _ _ _ (fun m hm eq => again ⟨m,hm,eq⟩)] at parked
    have direct : Z = Y := by simpa [first, run_append, run, place] using parked
    have off : run (run c (pre ++ (a.bottom,Z) :: gap)) bs.flatten g ≠ Y := by
      rw [← run_append, split, run_append]
      exact peak.2.1
    subst Z
    exact strict_cost (Nat.le_trans (by decide : 3 ≤ 4) w.pegs) w.stage w.cuts
      peak.1 lt off w.odd _ (low_nodup _ v.sorted)
      (List.mem_filter.mpr ⟨contains, by simp⟩) (fun _ h => low_le h)

def listed (cs : List (Column n p)) := cs.flatMap Column.disks

noncomputable def totalPrice (cs : List (Column n p)) := (cs.map Column.price).sum

variable {cs : List (Column n p)}

/-- The indices in order are p - 3 down to zero, and the lists partition
the ranks strictly below the largest outer rank. -/
structure Arrangement (cs : List (Column n p)) (u t : Nat) (Y : Fin p) (c : Board n p) : Prop where
  indices : cs.map Column.index = (List.range (p-2)).reverse
  valid : ∀ a ∈ cs, a.Valid u t Y c
  unique : (listed cs).Nodup
  ranks : ∀ i : Fin n, i ∈ listed cs ↔ i.val + 1 < u

private theorem moves_union {xs ys : List (Fin n)} (uniq : (xs ++ ys).Nodup)
    (m : List (Move n p)) : movesOf (xs ++ ys) m = movesOf xs m + movesOf ys m := by
  obtain ⟨l,r,_⟩ := List.nodup_append.mp uniq
  rw [← sum_moves m uniq, ← sum_moves m l, ← sum_moves m r, List.map_append, List.sum_append]

/-- Sum the actual moves in the initial columns. Only the column containing
g is needed for strictness. -/
theorem columns_cost (w : CostWindow u t Y c before bs post)
    (peak : Peak u Y (run c (before ++ bs.flatten)) g)
    (valid : ∀ a ∈ cs, a.Valid u t Y c) (uniq : (listed cs).Nodup) :
    totalPrice cs ≤ movesOf (listed cs) (before ++ bs.flatten) + (low g (listed cs)).length ∧
    (g ∈ listed cs →
      totalPrice cs < movesOf (listed cs) (before ++ bs.flatten) + (low g (listed cs)).length) := by
  induction cs with
  | nil => simp [totalPrice, listed]
  | cons a rest ih =>
    change (a.disks ++ listed rest).Nodup at uniq
    have h := column_cost w peak (valid a List.mem_cons_self)
    have r := ih (fun b hb => valid b (List.mem_cons_of_mem _ hb)) (List.nodup_append.mp uniq).2.1
    have split : listed (a :: rest) = a.disks ++ listed rest := rfl
    have sum : totalPrice (a :: rest) = a.price + totalPrice rest := rfl
    have parts : low g (a.disks ++ listed rest) = low g a.disks ++ low g (listed rest) :=
      List.filter_append _ _
    rw [split, sum, parts, List.length_append, moves_union uniq]
    refine ⟨by omega, ?_⟩
    intro hit
    rcases List.mem_append.mp hit with inHead | inTail
    · have := h.2 inHead
      omega
    · have := r.2 inTail
      omega

/-- The usual split plan on these columns is an upper bound. This step
does not assume that their sizes give an optimal split. -/
theorem split_bound {j : Nat}
    (indices : cs.map Column.index = (List.range (j+1)).reverse) :
    frameStewart (j+3) ((listed cs).length + 1) ≤ 2 * totalPrice cs + 1 := by
  induction j generalizing cs with
  | zero =>
    cases cs with
    | nil => simp at indices
    | cons a rest =>
      rw [List.range_succ, List.reverse_append] at indices
      simp at indices
      obtain ⟨z, rfl⟩ := indices
      have size : (listed [a]).length = a.disks.length := by simp [listed]
      have total : totalPrice [a] = frameStewart 3 a.disks.length := by
        simp [totalPrice, Column.price, z]
      rw [size, total, frameStewart_recurrence.1, frameStewart_recurrence.1, Nat.pow_succ]
      have := Nat.two_pow_pos a.disks.length
      omega
  | succ j ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton] at indices
    cases cs with
    | nil => simp at indices
    | cons a rest =>
      obtain ⟨idx, eq⟩ := List.cons.inj indices
      have bound := ih eq
      have plan := frameStewart_recurrence.2.2.1 j a.disks.length
        ((listed rest).length+1) (Nat.succ_pos _)
      have size : (listed (a :: rest)).length = a.disks.length + (listed rest).length :=
        List.length_append
      have total : totalPrice (a :: rest) =
          frameStewart (j+4) a.disks.length + totalPrice rest := by
        change frameStewart (a.index+3) _ + _ = _
        rw [idx]
        rfl
      rw [size, Nat.add_assoc a.disks.length, total]
      exact Nat.le_trans plan (by omega)

private theorem count_ranks {r : Nat} (room : r ≤ n) (nd : ds.Nodup)
    (mem : ∀ i : Fin n, i ∈ ds ↔ i.val < r) :
    ds.length = r := by
  have unique : (ds.map Fin.val).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (Fin.ext eq)) nd
  have iff : ∀ k : Nat, k ∈ ds.map Fin.val ↔ k ∈ List.range r := by
    intro k
    rw [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (mem i).mp hi
    · intro lt
      exact ⟨⟨k, by omega⟩, (mem _).mpr lt, rfl⟩
  have le := unique.length_le_of_subset (l₂ := List.range r) (fun {k} => (iff k).mp)
  have ge := (List.nodup_range (n := r)).length_le_of_subset
    (l₂ := ds.map Fin.val) (fun {k} => (iff k).mpr)
  simpa using Nat.le_antisymm le ge

theorem Arrangement.split (a : Arrangement cs u t Y c) (hp : 4 ≤ p) (room : u ≤ n)
    (pos : 0 < u) : frameStewart p u ≤ 2 * totalPrice cs + 1 := by
  have size : (listed cs).length = u - 1 := count_ranks (by omega) a.unique (by
    intro i
    rw [a.ranks]
    omega)
  have bound := split_bound (j := p-3) (cs := cs) (by
    rw [show p-3+1 = p-2 by omega]
    exact a.indices)
  rw [show p-3+3 = p by omega, size, Nat.sub_add_cancel pos] at bound
  exact bound

/-- Project the inner suffix and remove the unused peg Y. It still
moves every inner disk. The lower bound is the exact all-active formula. -/
private theorem inner_cost (hp : 4 ≤ p) (room : u + (p-2) ≤ n)
    (legal : LegalPath c post) (active : ∀ i : Fin n, u ≤ i.val → Visits post i)
    (safe : Avoids Y (high u c post)) :
    frameStewart (p-1) (n-u) + 2*(p-1) - 1 ≤ 4 * (high u c post).length := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q+4 := ⟨p-4, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = u+k := ⟨n-u, by omega⟩
  obtain ⟨xs, leg, letters, moved⟩ := projectUpper u c post legal
  have play : Plays k (high u c post) :=
    ⟨_, xs, leg, fun i => moved i (active _ (by simp)), letters⟩
  obtain ⟨V, ⟨b, ys, valid, all, eq⟩, same⟩ := Plays.shrink (k := q+2) play safe
  have len : ys.length = (high u c post).length := by
    rw [← same, List.length_map, ← eq, length_word]
  obtain ⟨f, cost, _, lower⟩ := grosu_exact (q+3) k (by omega)
  rw [ite_eq_right (by omega : ¬ k < q+3-1)] at cost
  have price := lower b ys valid all
  rw [show q+4-1 = q+3 by omega, Nat.add_sub_cancel_left, ← cost]
  omega

/-- Bound the cost of all outer moves with no assumption on the amount
of slack in the inner projection. The split at u need not be optimal. -/
theorem CostWindow.budget (w : CostWindow u t Y c before bs post) (pos : 0 < u) :
    2 * (before ++ bs.flatten ++ post).length ≤
      2 * (high u (run c (before ++ bs.flatten)) post).length + frameStewart p u + 1 := by
  have hp := w.pegs
  have room := w.large
  obtain ⟨f, cost, ⟨b, zs, leg, all, len⟩, _⟩ := grosu_exact p n (by omega)
  have upper := w.stage.optimal b zs leg all
  rw [ite_eq_right (by omega : ¬ n < p-1)] at cost
  have seen : ∀ i : Fin n, u ≤ i.val → Visits post i := by
    intro i hi
    rcases (visits_append ..).mp (w.stage.active i) with ⟨a, ha, eq⟩ | hit
    · have := w.old a ha
      omega
    · exact hit
  have inner := inner_cost hp room ((legalPath_append ..).mp w.stage.legal).2
    seen (Y := Y) (by rw [run_append]; exact w.stage.inner)
  have split := frameStewart_recurrence.2.2.1 (p-4) u (n-u) (by omega)
  rw [show p-4+4 = p by omega, show p-4+3 = p-1 by omega, show u+(n-u) = n by omega] at split
  omega

/-- If a peak exists at the last cut, each disk through the peak pays
once more in the suffix. A disk on Y has to let the peak enter. -/
theorem CostWindow.post_moves (w : CostWindow u t Y c before bs post)
    (peak : Peak u Y (run c (before ++ bs.flatten)) g) :
    ∀ i, i ≤ g → Visits post i := by
  have cover : ∀ X, X ≠ Y → ¬ Avoids X (high u (run c (before ++ bs.flatten)) post) := by
    rw [run_append]
    exact w.stage.cover
  have inner : Avoids Y (high u (run c (before ++ bs.flatten)) post) := by
    rw [run_append]
    exact w.stage.inner
  have obs : ∀ X, X ≠ Y → ∃ L R, before ++ bs.flatten = L ++ R ∧
      ∀ i : Fin n, i.val < u → run c L i ≠ X := by
    intro X ne
    obtain ⟨L, R, split, clear⟩ := w.star X ne
    exact ⟨L, R ++ bs.flatten, by rw [split, List.append_assoc], clear⟩
  obtain ⟨L, R, split, entry⟩ := peakReturns (by have := w.large; omega)
    w.stage.legal w.stage.active w.stage.optimal w.stage.initial peak inner w.old obs cover
  have legal := ((legalPath_append ..).mp w.stage.legal).2
  have old := peak.1
  intro i hi
  apply Classical.byContradiction
  intro idle
  by_cases atY : run c (before ++ bs.flatten) i = Y
  · have ne : i ≠ g := fun eq => peak.2.1 (eq ▸ atY)
    have start : run c (before ++ bs.flatten) g ≠ run c (before ++ bs.flatten) i := by
      rw [atY]
      exact peak.2.1
    rw [split] at legal idle
    have avoid := barrier i g (by omega) _ _ ((legalPath_append ..).mp legal).1
      (fun h => idle ((visits_append ..).mpr (.inl h)))
    exact (avoid.2 start).finish (entry.trans atY.symm)
  · exact cover _ atY (locked i (by omega) _ _ legal idle)

private theorem paid_suffix (small : ∀ i ∈ ds, i.val < u) (c : Board n p)
    (post : List (Move n p)) :
    movesOf ds post + (high u c post).length ≤ post.length := by
  induction post generalizing c with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    have h := ih (place c m.1 m.2)
    by_cases old : m.1.val < u
    · simp only [high, old, ↓reduceIte, movesOf, List.countP_cons, List.length_cons] at h ⊢
      split <;> omega
    · have notIn : m.1 ∉ ds := fun h => old (small _ h)
      simpa [high, old, movesOf, notIn, ← Nat.add_assoc] using h

/-- A putative peak cannot be the largest outer disk, since that disk
already moved and was larger than all other disks moved to date. -/
private theorem peak_listed (w : CostWindow u t Y c before bs post)
    (layout : Arrangement cs u t Y c)
    (peak : Peak u Y (run c (before ++ bs.flatten)) g) :
    g ∈ listed cs := by
  rw [layout.ranks]
  apply Classical.byContradiction
  intro last
  have seen : Visits (before ++ bs.flatten) g :=
    (visits_append ..).mpr (.inl (w.moves peak.1))
  have record : ∀ a ∈ before ++ bs.flatten, a.1 ≤ g := by
    intro a ha
    have := w.old a ha
    omega
  exact Visitor.record_move_is_last w.stage.legal w.stage.active w.stage.optimal
    seen record (w.post_moves peak g (Fin.le_refl _))

private theorem prefix_paid (w : CostWindow u t Y c before bs post)
    (layout : Arrangement cs u t Y c) (pos : 0 < u) :
    1 + movesOf (listed cs) (before ++ bs.flatten) ≤ (before ++ bs.flatten).length := by
  let b : Fin n := ⟨u-1, by have := w.large; omega⟩
  have absent : b ∉ listed cs := by rw [layout.ranks]; simp [b, Nat.sub_add_cancel pos]
  have nd : (b :: listed cs).Nodup := List.nodup_cons.mpr ⟨absent, layout.unique⟩
  have hit : Visits (before ++ bs.flatten) b :=
    (visits_append ..).mpr (.inl (w.moves (by simp only [b]; omega)))
  obtain ⟨m, hm, eq⟩ := hit
  have paid : 0 < movesOf [b] (before ++ bs.flatten) :=
    List.countP_pos_iff.mpr ⟨m, hm, by simp [eq]⟩
  have bound : movesOf (b :: listed cs) (before ++ bs.flatten) ≤ (before ++ bs.flatten).length :=
    List.countP_le_length
  rw [movesOf_cons _ _ _ nd] at bound
  omega

/-- The strict column cost, the unlisted outer bottom and the remaining
moves of the low disks exceed the all-active budget. -/
theorem no_peak (w : CostWindow u t Y c before bs post) (layout : Arrangement cs u t Y c) :
    ¬ Peak u Y (run c (before ++ bs.flatten)) g := by
  intro peak
  have old := peak.1
  have pos : 0 < u := by omega
  have total := (columns_cost w peak layout.valid layout.unique).2 (peak_listed w layout peak)
  have first := prefix_paid w layout pos
  have nd : (low g (listed cs)).Nodup := layout.unique.sublist List.filter_sublist
  have last : (low g (listed cs)).length ≤ movesOf (low g (listed cs)) post := by
    rw [← Nat.mul_one (low g (listed cs)).length]
    apply pay_each _ nd
    intro i hi
    obtain ⟨m, hm, eq⟩ := w.post_moves peak i (low_le hi)
    exact List.countP_pos_iff.mpr ⟨m, hm, by simp [eq]⟩
  have small : ∀ i ∈ low g (listed cs), i.val < u := by
    intro i hi
    have := low_le hi
    omega
  have suffix := paid_suffix small (run c (before ++ bs.flatten)) post
  have bound := layout.split w.pegs (by have := w.large; omega) pos
  have budget := w.budget pos
  rw [List.length_append] at budget
  omega

/-- By the last cut all outer disks have gathered on Y. They never move
again in the rest of the all-active path. This is conditional on the
window and the initial column data, not a construction of those data. -/
theorem settled (w : CostWindow u t Y c before bs post) (layout : Arrangement cs u t Y c) :
    ∀ i : Fin n, i.val < u →
      run c (before ++ bs.flatten) i = Y ∧ ¬ Visits post i := by
  have gathered : ∀ i : Fin n, i.val < u → run c (before ++ bs.flatten) i = Y := by
    obtain ⟨r, le, max, hit⟩ := topRank u (fun i => run c (before ++ bs.flatten) i ≠ Y)
    rcases hit with zero | ⟨g, eq, off⟩
    · exact fun i hi => Classical.byContradiction (max i (by omega) hi)
    · have peak : Peak u Y (run c (before ++ bs.flatten)) g := by
        refine ⟨by omega, off, ?_⟩
        intro i old out
        have h : ¬ r ≤ i.val := fun h => max i h old out
        omega
      exact False.elim (no_peak w layout peak)
  have safe : Avoids Y (high u (run c (before ++ bs.flatten)) post) := by
    rw [run_append]
    exact w.stage.inner
  have still := parkedFrom (r := 0) w.stage.legal w.stage.active w.stage.optimal
    w.stage.initial (fun i _ hi => gathered i hi) safe
  exact fun i hi => ⟨gathered i hi, still i (Nat.zero_le _) hi⟩

end Hanoi.Replay.Budget
