module

public import Profile

@[expose] public section

/-!
# Maximum possible number of labelled midpoint boards

The number of choices for all but the first column bounds the number
of length tuples. We determine exactly when this bound is sharp. With
i+3 pegs the threshold is physical level t+2 ≥ i.
-/

namespace Hanoi.Replay.Plateau
open Propagation CountAll Profile

set_option autoImplicit false

variable {i t k n m a b x : Nat}

private theorem widthOne (i : Nat) : width i 1 = i+1 := by
  induction i with
  | zero => rw [width]
  | succ i ih =>
    rw [width,width]
    rw [show 0+1=1 by rfl,ih]
    omega

private theorem four (l : Nat) : width 1 l = l+1 := by
  induction l with
  | zero => rw [width]
  | succ l ih =>
    rw [width,width,show 0+1=1 by rfl,ih]

/-- Pascal recurrence in multiplicative form. -/
theorem ratio (k l : Nat) : (k+1)*width (k+1) l = (l+1)*width k (l+1) := by
  induction k generalizing l with
  | zero =>
    rw [four,width,Nat.one_mul,Nat.mul_one]
  | succ k prev =>
    induction l with
    | zero =>
      rw [width,widthOne]
      omega
    | succ l ih =>
      conv => lhs; rw [width,Nat.mul_add,ih]
      conv => rhs; rw [width,Nat.mul_add]
      have step := prev (l+1)
      rw [Nat.succ_mul (k+1) (width (k+1) (l+1)),
        Nat.succ_mul (l+1) (width (k+1) (l+1))]
      omega

theorem dominant (i t : Nat) :
    width i (t+2) ≤ 2 * width i (t+1) ↔ i ≤ t+2 := by
  cases i with
  | zero => simp [width]
  | succ i =>
    have eq : (i+1)*width (i+1) (t+1) = (t+2)*width i (t+2) := ratio i (t+1)
    have pos := width_pos i (t+2)
    conv => lhs; lhs; rw [width]
    rw [show t+1+1=t+2 by omega]
    constructor
    · intro h
      have a := Nat.mul_le_mul_left (i+1)
        (show width i (t+2) ≤ width (i+1) (t+1) by omega)
      rw [eq] at a
      exact Nat.le_of_mul_le_mul_right a pos
    · intro h
      have a := Nat.mul_le_mul_right (width i (t+2)) h
      rw [← eq] at a
      have := Nat.le_of_mul_le_mul_left a (Nat.succ_pos _)
      omega

/-- Product of the independent numbers of choices for k columns. -/
def product (t : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (width k (t+1) + 1) * product t k

/-- Sum over degrees strictly below m. -/
private def pref (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => pref f m + f m

private theorem shiftSum (f : Nat → Nat) (m a n : Nat) (room : a+n ≤ m+1) :
    ((List.range' a n).map (fun u => f (m-u))).sum + pref f (m+1-a-n) =
      pref f (m+1-a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.sum_cons,Nat.add_assoc,
      show m+1-a-(n+1) = m+1-(a+1)-n by omega,ih (a+1) (by omega),
      show m+1-a=(m-a)+1 by omega,show m+1-(a+1)=m-a by omega,pref]
    omega

private theorem window (t k m : Nat) :
    coefficient t (k+1) m + pref (coefficient t k) (m-start k (t+2)) =
      pref (coefficient t k) (m+1-start k (t+1)) := by
  have total : start k (t+2) = start k (t+1) + width k (t+1) := next_start k (t+1)
  rw [coefficient,exponents]
  by_cases small : m+1 < start k (t+1)
  · rw [show min m (start k (t+2))+1-start k (t+1) = 0 by omega,
      show m-start k (t+2) = 0 by omega,show m+1-start k (t+1) = 0 by omega]
    rfl
  have eq := shiftSum (coefficient t k) m (start k (t+1))
    (min m (start k (t+2))+1-start k (t+1)) (by omega)
  rw [show m+1-start k (t+1) - (min m (start k (t+2))+1-start k (t+1))
    = m-start k (t+2) by omega] at eq
  exact eq


private theorem delta (f : Nat → Nat) (m a : Nat) :
    pref (pref f) (m+1-a) = pref (pref f) (m-a) + pref f (m-a) := by
  by_cases le : a ≤ m
  · rw [show m+1-a = m-a+1 by omega,pref]
  · rw [show m+1-a=0 by omega,show m-a=0 by omega]
    rfl

private theorem windowSum (t k m : Nat) :
    pref (coefficient t (k+1)) m + pref (pref (coefficient t k)) (m-start k (t+2)) =
      pref (pref (coefficient t k)) (m+1-start k (t+1)) := by
  induction m with
  | zero =>
    have pos : 0 < start k (t+1) := by
      rw [next_start]; have := width_pos k t; omega
    rw [show 0+1-start k (t+1)=0 by omega, Nat.zero_sub]
    rfl
  | succ m ih =>
    have one := window t k m
    rw [pref,delta,delta _ (m+1)]
    omega

private theorem linear {f : Nat → Nat} {z : Nat} (lo : a ≤ b)
    (flat : ∀ j, a ≤ j → f j = z) :
    pref f b = pref f a + (b-a)*z := by
  induction b with
  | zero => rw [show a=0 by omega]; simp
  | succ b ih =>
    by_cases eq : a = b+1
    · rw [eq]; simp
    rw [pref,flat b (by omega),ih (by omega),show b+1-a=b-a+1 by omega,Nat.succ_mul]
    omega

/-- Once all degrees have been summed the total is the product of the
lengths of the exponent intervals. -/
private theorem total (endAt : limit (t+2) k < m) :
    pref (coefficient t k) m = product t k := by
  induction k generalizing m with
  | zero =>
    rw [limit] at endAt
    have tail : ∀ j, 1 ≤ j → coefficient t 0 j = 0 := by
      intro j hj
      rw [coefficient,ite_eq_right (by omega)]
    rw [linear (a := 1) (by omega) tail]
    simp [pref,coefficient,product]
  | succ k ih =>
    rw [limit] at endAt
    have next : start k (t+2) = start k (t+1) + width k (t+1) := next_start k (t+1)
    have line := windowSum t k m
    have flat (j) (ge : m-start k (t+2) ≤ j) :
        pref (coefficient t k) j = product t k := ih (by omega)
    rw [linear (b := m+1-start k (t+1)) (by omega) flat,
      show m+1-start k (t+1) - (m-start k (t+2)) = width k (t+1)+1 by omega] at line
    rw [product]
    omega

private theorem mono (f : Nat → Nat) (le : a ≤ b) : pref f a ≤ pref f b := by
  induction b with
  | zero => rw [show a=0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a = b+1
    · rw [eq]; exact Nat.le_refl _
    conv => rhs; rw [pref]
    have := ih (by omega)
    omega

private theorem pref_first (t k m : Nat) :
    pref (coefficient t k) m = 0 ↔ m ≤ limit (t+1) k := by
  constructor
  · intro zero
    apply Nat.le_of_not_gt
    intro large
    have done := mono (coefficient t k) large
    rw [pref,leftEnd] at done
    omega
  · intro small
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pref,ih (by omega),outside (.inl (by omega))]

private theorem pref_last (t k m : Nat) :
    pref (coefficient t k) m ≤ product t k ∧
      (pref (coefficient t k) m = product t k ↔ limit (t+2) k < m) := by
  have full := total (t := t) (k := k) (m := limit (t+2) k+1) (by omega)
  rw [pref,rightEnd] at full
  by_cases before : m ≤ limit (t+2) k
  · have := mono (coefficient t k) before
    omega
  · exact ⟨Nat.le_of_eq (total (by omega)),fun _ => by omega,total⟩


private theorem where_full (t k m : Nat) :
    coefficient t (k+1) m ≤ product t k ∧
    (coefficient t (k+1) m = product t k ↔
      limit (t+2) k + start k (t+1) ≤ m ∧ m ≤ limit (t+1) k + start k (t+2)) := by
  have compare := window t k m
  have zero := pref_first t k (m-start k (t+2))
  have all := pref_last t k (m+1-start k (t+1))
  omega

private theorem pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => rw [factorial]; exact Nat.mul_pos (by omega) ih

/-- Equality occurs exactly when *every* length choice for the i later
columns can be completed by a permitted first-column size. -/
theorem saturation (i t x : Nat) :
    boards i t x ≤ factorial (i+1) * product t i ∧
    (boards i t x = factorial (i+1) * product t i ↔
      width i (t+2) - width i (t+1) ≤ x ∧ x ≤ width i (t+1)) := by
  have sum : limit (t+2) (i+1) = limit (t+1) (i+1) + width i (t+2) := by
    have startLow := Profile.endpoint t i
    have startHigh : limit (t+2) (i+1) + 1 = start i (t+3) := Profile.endpoint (t+1) i
    rw [next_start i (t+2)] at startHigh
    omega
  rw [limit,limit] at sum
  have step : start i (t+2) = start i (t+1) + width i (t+1) := next_start _ _
  unfold boards
  rw [limit]
  obtain ⟨bound,sharp⟩ := where_full t i (limit (t+1) i + start i (t+1) + x)
  refine ⟨Nat.mul_le_mul_left _ bound,?_⟩
  rw [Nat.mul_right_inj (Nat.ne_of_gt (pos _)),sharp]
  omega

/-- The independent-choice upper bound on the maximum is attained if
and only if the physical level is at least the peg count minus three. -/
theorem peak (i t : Nat) :
    boards i t (firstPeak i t) ≤ factorial (i+1) * product t i ∧
    (boards i t (firstPeak i t) = factorial (i+1) * product t i ↔ i ≤ t+2) := by
  refine ⟨(saturation i t _).1,?_⟩
  rw [(saturation i t _).2,← dominant]
  unfold firstPeak
  omega

/-- Exact count of physical midpoint boards on the whole saturated
interval of offsets. -/
theorem peakBoards {S T : Fin (i+3)} (ne : S ≠ T) (level : 1 ≤ t)
    (lo : width i (t+2) - width i (t+1) ≤ x) (hi : x ≤ width i (t+1)) :
    CountFive.Exactly (factorial (i+1) * product t i)
      (fun c : Board (start i (t+2)+x) (i+3) => Positions.Midpoint S T c) := by
  have le : width i (t+1) ≤ width i (t+2) := by
    cases i with
    | zero => simp [width]
    | succ i =>
      conv => rhs; rw [width]
      exact Nat.le_add_right _ _
  rw [← (saturation i t x).2.mpr ⟨lo,hi⟩]
  exact Profile.count ne level (by omega)

end Hanoi.Replay.Plateau
