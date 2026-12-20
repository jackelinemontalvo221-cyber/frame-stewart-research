import Solution

/- This file checks the interpretation, not a second proof of the hard lower bound.
   The public definitions below do not refer to the Hanoi or Arxiv namespaces. -/
namespace IndependentAudit

abbrev Board (n p : Nat) := Fin n → Fin p

-- A disk is exposed when no smaller disk is on the same peg.
def OnTop {n p : Nat} (c : Board n p) (d : Fin n) : Prop :=
  ∀ i, c i = c d → d ≤ i

def Step {n p : Nat} (x y : Board n p) : Prop :=
  ∃ d, OnTop x d ∧ OnTop y d ∧ x d ≠ y d ∧ ∀ i, i ≠ d → y i = x i

def Transfer {p : Nat} (n : Nat) (a b : Fin p) (m : Nat) : Prop :=
  ∃ c : Fin (m + 1) → Board n p, c 0 = (fun _ => a) ∧ c (Fin.last m) = (fun _ => b) ∧
    ∀ i : Fin m, Step (c i.castSucc) (c i.succ)

-- The minimum over positive splits is expressed as attainment and a lower bound
-- for every candidate. In particular there is no empty parked tower here.
structure Standard (F : Nat → Nat → Nat) : Prop where
  three : ∀ n, F 3 n = 2 ^ n - 1
  zero : ∀ p, 3 ≤ p → F p 0 = 0
  one : ∀ p, 3 ≤ p → F p 1 = 1
  bound : ∀ p u k, 4 ≤ p → 0 < u → 0 < k →
    F p (u+k) ≤ 2 * F p u + F (p-1) k
  attain : ∀ p n, 4 ≤ p → 2 ≤ n → ∃ u k, 0 < u ∧ 0 < k ∧ n = u+k ∧
    F p n = 2 * F p u + F (p-1) k

def Minimum {p : Nat} (n : Nat) (a b : Fin p) (m : Nat) : Prop :=
  Transfer n a b m ∧ ∀ l, Transfer n a b l → m ≤ l

theorem unique {F G : Nat → Nat → Nat} (f : Standard F) (g : Standard G)
    (n p : Nat) (hp : 3 ≤ p) : F p n = G p n := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases e : p = 3
    · subst p
      exact (f.three n).trans (g.three n).symm
    have pp : 4 ≤ p := by omega
    have pred : 3 ≤ p-1 := by omega
    by_cases h : 2 ≤ n
    · obtain ⟨u,k,hu,hk,split,Ef⟩ := f.attain p n pp h
      obtain ⟨v,j,hv,hj,cut,Eg⟩ := g.attain p n pp h
      have left := f.bound p v j pp hv hj
      have right := g.bound p u k pp hu hk
      rw [← cut, ih v (by omega) p hp, ih j (by omega) (p-1) pred] at left
      rw [← split, ← ih u (by omega) p hp, ← ih k (by omega) (p-1) pred] at right
      exact Nat.le_antisymm (left.trans_eq Eg.symm) (right.trans_eq Ef.symm)
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
    · exact (f.zero p hp).trans (g.zero p hp).symm
    · exact (f.one p hp).trans (g.one p hp).symm

open Arxiv.«2505.12941»

theorem step_iff {n p : Nat} (x y : Board n p) : Step x y ↔ LegalMove x y := by
  constructor
  · rintro ⟨d,tx,ty,ne,same⟩
    refine ⟨d,ne,fun i h => (same i h).symm,?_⟩
    intro i lt
    refine ⟨fun eq => (not_le_of_gt lt) (tx i eq),?_⟩
    intro eq
    exact (not_le_of_gt lt) (ty i ((same i (ne_of_lt lt)).trans eq))
  · rintro ⟨d,ne,same,clear⟩
    refine ⟨d,?_,?_,ne,fun i h => (same i h).symm⟩
    · intro i eq
      exact le_of_not_gt fun lt => (clear i lt).1 eq
    · intro i eq
      exact le_of_not_gt fun lt => (clear i lt).2 ((same i (ne_of_lt lt)).trans eq)

theorem transfer_iff {p : Nat} (n : Nat) (a b : Fin p) (m : Nat) :
    Transfer n a b m ↔ m ∈ transferLengths n a b := by
  constructor
  · rintro ⟨c,ha,hb,hc⟩
    exact ⟨c,ha,hb,fun i => (step_iff _ _).mp (hc i)⟩
  · rintro ⟨c,ha,hb,hc⟩
    exact ⟨c,ha,hb,fun i => (step_iff _ _).mpr (hc i)⟩

theorem official_standard : Standard frameStewart := by
  refine ⟨Bridge.three,fun p _ => frameStewart_zero p,fun p _ => frameStewart_one p,?_,?_⟩
  · intro p u k hp hu hk
    obtain ⟨i,rfl⟩ : ∃ i, p = i+4 := ⟨p-4,by omega⟩
    exact Bridge.split_le i u k hu hk
  · intro p n hp hn
    obtain ⟨i,rfl⟩ : ∃ i, p = i+4 := ⟨p-4,by omega⟩
    exact Bridge.split_attained i n hn

theorem nonvacuous : ∃ F, Standard F := ⟨_, official_standard⟩

theorem all_pegs (F : Nat → Nat → Nat) (h : Standard F) (n p : Nat)
    (hp : 3 ≤ p) (a b : Fin p) (ab : a ≠ b) : Minimum n a b (F p n) := by
  rw [unique h official_standard n p hp]
  have least := Bridge.least p n hp a b ab
  exact ⟨(transfer_iff n a b _).mpr least.1,
    fun l tr => least.2 ((transfer_iff n a b l).mp tr)⟩

theorem five (n : Nat) (a b : Fin 5) (ab : a ≠ b) :
    ∃ F, Standard F ∧ Minimum n a b (F 5 n) ∧
      ∀ G, Standard G → Minimum n a b (G 5 n) :=
  ⟨_,official_standard, all_pegs _ official_standard n 5 (by decide) a b ab,
    fun G g => all_pegs G g n 5 (by decide) a b ab⟩

#print axioms Arxiv.«2505.12941».frame_stewart
#print axioms FrameStewart.optimal
#print axioms nonvacuous
#print axioms all_pegs
#print axioms five
end IndependentAudit
