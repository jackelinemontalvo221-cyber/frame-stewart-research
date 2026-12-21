module

public import Parity

@[expose] public section

/-!
# Reconstructing full intervals from a shorter tower transfer

The time scale is arbitrary. In particular, an observation can have the
same outer time as an earlier observation if no outer disk moved in between.
We separate the time argument, which uses only the projections, from the
proof that a legal inner move witnesses a clear cut of the outer path.
-/

namespace Hanoi.Replay.Coverage
open Essential Parity Shortcut

set_option autoImplicit false

variable {p n : Nat}

abbrev Events (p : Nat) := Nat → Edge p → Prop
abbrev Pegs (p : Nat) := Fin p → Prop

variable {F G : Events p} {P : Pegs p} {a b c k m : Nat} {s y : Fin p}

def Saw (F : Events p) (a b : Nat) (x y : Fin p) : Prop :=
  ∃ i, a ≤ i ∧ i ≤ b ∧ F i (edge x y)

theorem Saw.symm {x z : Fin p} (h : Saw F a b x z) : Saw F a b z x := by
  unfold Saw at *
  rw [edge_symm]
  exact h

def Star (F : Events p) (P : Pegs p) (s : Fin p) (a b : Nat) : Prop :=
  ∀ z, P z → s ≠ z → Saw F a b s z

def Full (F : Events p) (P : Pegs p) (a b : Nat) : Prop :=
  ∀ x z, P x → P z → x ≠ z → Saw F a b x z

/-- Both sides of a split can observe its boundary. -/
inductive Chain (F : Events p) (P : Pegs p) : Nat → Nat → Nat → Prop
  | nil (a : Nat) : Chain F P 0 a a
  | step {k a b c : Nat} : a ≤ b → Full F P a b → Chain F P k b c →
      Chain F P (k+1) a c

def Pattern (F : Events p) (P : Pegs p) (s : Fin p) (k a b : Nat) : Prop :=
  ∃ c, a ≤ c ∧ Star F P s a c ∧ Chain F P k c b

theorem Chain.le (h : Chain F P k a b) : a ≤ b := by
  induction h with
  | nil => exact Nat.le_refl _
  | step ab _ _ ih => exact Nat.le_trans ab ih

theorem Chain.append (h : Chain F P k a b) (g : Chain F P m b c) :
    Chain F P (k+m) a c := by
  induction h with
  | nil => simpa using g
  | @step k a x b ax f _ ih =>
    rw [show k + 1 + m = k + m + 1 by omega]
    exact .step ax f (ih g)

/-- This covers any nondecreasing change of observation times, including
projection to the number of outer moves already made. -/
theorem map_chain (f : Nat → Nat) (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (map : ∀ t e, F t e → G (f t) e) (h : Chain F P k a b) :
    Chain G P k (f a) (f b) := by
  induction h with
  | nil => exact .nil _
  | step ab full _ ih =>
    refine .step (mono _ _ ab) ?_ ih
    intro x z px pz ne
    obtain ⟨t,lo,hi,hit⟩ := full x z px pz ne
    exact ⟨_, mono _ _ lo, mono _ _ hi, map _ _ hit⟩

theorem map_pattern (f : Nat → Nat) (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (map : ∀ t e, F t e → G (f t) e) (h : Pattern F P s k a b) :
    Pattern G P s k (f a) (f b) := by
  obtain ⟨d,le,star,chain⟩ := h
  refine ⟨f d, mono _ _ le, ?_, map_chain f mono map chain⟩
  intro z pz ne
  obtain ⟨t,lo,hi,hit⟩ := star z pz ne
  exact ⟨_, mono _ _ lo, mono _ _ hi, map _ _ hit⟩

/-- The other half is read from the opposite corner. -/
theorem reverse_chain (f : Nat → Nat) (anti : ∀ i j, i ≤ j → f j ≤ f i)
    (map : ∀ t e, F t e → G (f t) e) (h : Chain F P k a b) :
    Chain G P k (f b) (f a) := by
  induction h with
  | nil => exact .nil _
  | step ab full _ ih =>
    apply ih.append (m := 1)
    refine .step (anti _ _ ab) ?_ (.nil _)
    intro x z px pz ne
    obtain ⟨t,lo,hi,hit⟩ := full x z px pz ne
    exact ⟨_, anti _ _ hi, anti _ _ lo, map _ _ hit⟩

/-- Add one star to a complete graph on the remaining pegs. -/
theorem add_star (h : Star F P y a b)
    (tail : Full F (fun x => P x ∧ x ≠ y) a b) : Full F P a b := by
  intro x z px pz ne
  by_cases ex : x = y
  · subst x
    exact h z pz ne
  by_cases ez : z = y
  · subst z
    exact (h x px (Ne.symm ne)).symm
  exact tail x z ⟨px,ex⟩ ⟨pz,ez⟩ ne

theorem pair {z : Fin p} (only : ∀ x, P x → x = s ∨ x = z)
    (e : Saw F a b s z) : Full F P a b := by
  intro x w px pw ne
  rcases only x px with hx | hx <;> rcases only w pw with hw | hw <;>
    subst x <;> subst w
  · exact (ne rfl).elim
  · exact e
  · exact e.symm
  · exact (ne rfl).elim

/-- After a forward half and a reversed half, extend the terminal star
through the end of the larger problem. The remaining pegs must cover
all pairs on that suffix. When the two halves have no complete blocks,
the terminal star starts at the pivot itself. -/
theorem splice {l r : Nat} (head : Pattern F P s k a b)
    (back : Pattern G P y k l r)
    (f : Nat → Nat) (anti : ∀ i j, i ≤ j → f j ≤ f i)
    (map : ∀ t e, G t e → F (f t) e)
    (same : f r = b) (end_le : f l ≤ c)
    (rest : Full F (fun x => P x ∧ x ≠ y) (if k = 0 then b else f l) c) :
    Pattern F P s (2*k+1) a c := by
  obtain ⟨t,at',star,first⟩ := head
  obtain ⟨d,ld,terminal,second⟩ := back
  have rev := reverse_chain f anti map second
  rw [same] at rev
  have le : f d ≤ c := Nat.le_trans (anti _ _ ld) end_le
  have last : Star F P y (f d) c := by
    intro z pz ne
    obtain ⟨i,li,id',hit⟩ := terminal z pz ne
    exact ⟨_, anti _ _ id', Nat.le_trans (anti _ _ li) end_le, map _ _ hit⟩
  have bound : f d ≤ (if k = 0 then b else f l) := by
    split
    · rename_i hk
      subst k
      cases second
      exact Nat.le_of_eq same
    · exact anti _ _ ld
  have complete : Full F P (f d) c := by
    apply add_star last
    intro x z px pz ne
    obtain ⟨i,lo,hi,hit⟩ := rest x z px pz ne
    exact ⟨_, Nat.le_trans bound lo, hi, hit⟩
  refine ⟨t,at',star,?_⟩
  rw [show 2*k+1 = k+k+1 by omega]
  exact (first.append rev).append (.step le complete (.nil _))

theorem number {t : Nat} (ht : 3 ≤ t) :
    2 * (2 ^ (t-3) - 1) + 1 = 2 ^ (t-2) - 1 := by
  have pos : 0 < 2 ^ (t-3) := Nat.two_pow_pos _
  rw [show t-2 = t-3+1 by omega, Nat.pow_succ]
  omega


/-! Reachable simultaneous vacancies on an outer trajectory. -/

variable {u : Nat} {d : Board n p} {ms : List (Move n p)} {Y : Fin p}

def Clear (u : Nat) (d : Board n p) (ms : List (Move n p)) : Events p :=
  fun t e => ∀ i : Fin n, i.val < u →
    run d (ms.take t) i ≠ e.1 ∧ run d (ms.take t) i ≠ e.2

def Others (Y : Fin p) : Pegs p := fun x => x ≠ Y

theorem span (h : Full (Clear u d ms) (Others Y) a b) :
    FullCuts u Y (run d (ms.take a)) ((ms.drop a).take (b-a)) := by
  intro x z px pz ne
  obtain ⟨t,lo,hi,hit⟩ := h x z px pz ne
  refine ⟨(ms.drop a).take (t-a), ((ms.drop a).take (b-a)).drop (t-a), ?_, ?_⟩
  · have q := List.take_append_drop (t-a) ((ms.drop a).take (b-a))
    rw [List.take_take, Nat.min_eq_left (by omega)] at q
    exact q.symm
  · intro i hi'
    rw [← run_append, ← List.take_add, show a + (t-a) = t by omega]
    have seen := hit i hi'
    unfold edge at seen
    split at seen
    · exact seen
    · exact seen.symm

theorem blocks (h : Chain (Clear u d ms) (Others Y) k a b) :
    ∃ bs, bs.length = k ∧ bs.flatten = (ms.drop a).take (b-a) ∧
      FullBlocks u Y (run d (ms.take a)) bs := by
  induction h with
  | nil => exact ⟨[],rfl,by simp, trivial⟩
  | @step k a b c ab full tail ih =>
    have bc := tail.le
    obtain ⟨bs,size,all,covered⟩ := ih
    refine ⟨(ms.drop a).take (b-a) :: bs, by simp [size], ?_, span full, ?_⟩
    · rw [List.flatten_cons, all, show c-a = b-a+(c-b) by omega, List.take_add,
        List.drop_drop, show a+(b-a) = b by omega]
    · rw [← run_append, ← List.take_add, show a+(b-a) = b by omega]
      exact covered

/-- The initial star releases each non-target peg. -/
theorem exposed (h : Star (Clear u d ms) (Others Y) s a b)
    (hp : 3 ≤ p) (x : Fin p) (hx : x ≠ Y) :
    ∃ t, t ≤ b ∧ ∀ i : Fin n, i.val < u → run d (ms.take t) i ≠ x := by
  by_cases e : s = x
  · subst x
    obtain ⟨z, zs, zy⟩ := spare_peg hp s Y
    obtain ⟨t,_,hi,seen⟩ := h z zy zs.symm
    refine ⟨t,hi,fun i small => ?_⟩
    have clear := seen i small
    unfold edge at clear
    split at clear
    · exact clear.1
    · exact clear.2
  · obtain ⟨t,_,hi,seen⟩ := h x hx e
    refine ⟨t,hi,fun i small => ?_⟩
    have clear := seen i small
    unfold edge at clear
    split at clear
    · exact clear.2
    · exact clear.1


/-! Filtering the original moves at the group boundary. -/

/-- The real outer motions before H, obtained from the original half path. -/
def outer (u : Nat) (xs : List (Move n p)) : List (Move n p) :=
  xs.filter (fun a => decide (a.1.val < u))

/-- Outer moves before a zero-based inner observation. After the last
observation the value saturates at the total number of outer moves. -/
def tick (u : Nat) : List (Move n p) → Nat → Nat
  | [], _ => 0
  | a :: xs, t => if a.1.val < u then tick u xs t + 1
    else if t = 0 then 0 else tick u xs (t-1)

theorem monotone_tick (xs : List (Move n p)) (i j : Nat) (ij : i ≤ j) :
    tick u xs i ≤ tick u xs j := by
  induction xs generalizing i j with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [tick]
    split
    · exact Nat.succ_le_succ (ih i j ij)
    · split
      · exact Nat.zero_le _
      · rw [ite_eq_right (show j ≠ 0 by omega)]
        exact ih _ _ (by omega)

theorem last_tick (b : Board n p) (xs : List (Move n p)) :
    tick u xs (high u b xs).length = (outer u xs).length := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih =>
    by_cases small : a.1.val < u
    · simp [outer, tick, high, small, show ∀ d, tick u xs (high u d xs).length =
        (outer u xs).length from ih]
    · simp [outer, tick, high, small, show ∀ d, tick u xs (high u d xs).length =
        (outer u xs).length from ih]

def read (w : Word p) : Events p := fun t e => w[t]? = some e

/-- Only the outer positions must agree at the start. The larger disks
in the clipped path need not have the same starting positions. -/
theorem observation {b : Board n p}
    (leg : LegalPath b ms) (agree : ∀ i : Fin n, i.val < u → d i = b i)
    (t : Nat) (e : Edge p) (seen : read (high u b ms) t e) :
    Clear u d (outer u ms) (tick u ms t) e := by
  induction ms generalizing b d t with
  | nil => simp [read, high] at seen
  | cons a xs ih =>
    obtain ⟨step,tail⟩ := leg
    by_cases small : a.1.val < u
    · rw [high, ite_eq_left small] at seen
      have agree' : ∀ i : Fin n, i.val < u →
          place d a.1 a.2 i = place b a.1 a.2 i := by
        intro i lo
        by_cases h : i = a.1
        · simp [place,h]
        · simp [place,h,agree i lo]
      have fact := ih tail agree' t seen
      simpa only [Clear, outer, List.filter_cons, decide_eq_true_eq, small, ite_true,
        tick, List.take_succ_cons, run] using fact
    · rw [high, ite_eq_right small] at seen
      have agree' : ∀ i : Fin n, i.val < u → d i = place b a.1 a.2 i := by
        intro i lo
        simp [place, show i ≠ a.1 by omega, agree i lo]
      cases t with
      | zero =>
        simp only [read, List.getElem?_cons_zero, Option.some.injEq] at seen
        subst e
        intro i lo
        have vacant := step.2 i (show i < a.1 by omega)
        have same := agree i lo
        rw [tick, ite_eq_right small, ite_eq_left rfl, List.take_zero, run, same]
        unfold edge
        split
        · exact vacant
        · exact vacant.symm
      | succ t =>
        have fact := ih tail agree' t (by simpa [read] using seen)
        simpa [outer, tick, small] using fact


/-- Apply a star followed by complete pair intervals in Q to the actual
outer part of W. The output uses precisely the hypotheses on clear cuts
used by strictDescent, peakReturns and strict_cost. -/
theorem project_pattern {b : Board n p}
    (hp : 3 ≤ p) (leg : LegalPath b ms)
    (agree : ∀ i : Fin n, i.val < u → d i = b i)
    (pat : Pattern (read (high u b ms)) (Others Y) s k 0 (high u b ms).length) :
    ∃ gap bs, outer u ms = gap ++ bs.flatten ∧ bs.length = k ∧
      FullBlocks u Y (run d gap) bs ∧
      ∀ x, x ≠ Y → ∃ l r, gap = l ++ r ∧
        ∀ i : Fin n, i.val < u → run d l i ≠ x := by
  have lifted := map_pattern (tick u ms) (monotone_tick ms) (observation leg agree) pat
  rw [last_tick] at lifted
  obtain ⟨t,_,star,ch⟩ := lifted
  obtain ⟨bs,len,eq,good⟩ := blocks ch
  have le := ch.le
  refine ⟨(outer u ms).take t,bs,?_,len,good,?_⟩
  · rw [eq, ← List.drop_take, List.take_length, List.take_append_drop]
  · intro x hx
    obtain ⟨i,hi,hit⟩ := exposed star hp x hx
    refine ⟨(outer u ms).take i, ((outer u ms).take t).drop i, ?_, hit⟩
    have q := List.take_append_drop i ((outer u ms).take t)
    rw [List.take_take, Nat.min_eq_left hi] at q
    exact q.symm


end Hanoi.Replay.Coverage
