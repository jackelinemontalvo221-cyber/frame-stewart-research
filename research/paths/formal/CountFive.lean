module

public import Converse

@[expose] public section

/-!
# Counting labelled midpoint codes on five pegs

The physical level is t + 2. The last column has size t+1 or t+2.
Fixing that size leaves a single interval of possible middle column
sizes. Every choice of lengths gives six label orders.
-/

namespace Hanoi.Replay.CountFive
open Essential Propagation Converse

set_option autoImplicit false

variable {n t : Nat} {S T : Fin 5}

/-- An explicit cardinality witness, with no finiteness assumption on
the ambient type. -/
def Exactly {α : Type} (k : Nat) (R : α → Prop) : Prop :=
  ∃ f : Fin k → α, (∀ i j, f i = f j → i = j) ∧ ∀ x, R x ↔ ∃ i, f i = x

def raw (e : Fin 6) : Fin 3 × Fin 3 × Fin 3 :=
  match e.val with
  | 0 => (0,1,2)
  | 1 => (0,2,1)
  | 2 => (1,0,2)
  | 3 => (1,2,0)
  | 4 => (2,0,1)
  | _ => (2,1,0)

private theorem raw_nodup : ∀ e : Fin 6, [(raw e).1, (raw e).2.1, (raw e).2.2].Nodup :=
  by decide

private theorem raw_inj : ∀ e f : Fin 6, raw e = raw f → e = f :=
  by decide

private theorem raw_cover : ∀ A B C : Fin 3, [A,B,C].Nodup →
    ∃ e : Fin 6, raw e = (A,B,C) :=
  by decide

def peg (S T : Fin 5) (x : Fin 3) : Fin 5 :=
  liftPeg S (liftPeg (omitPeg S T) x)

private theorem peg_inj {x y : Fin 3} (eq : peg S T x = peg S T y) : x = y :=
  lift_inj _ (lift_inj _ eq)

private theorem peg_safe (ne : S ≠ T) (x : Fin 3) : peg S T x ≠ S ∧ peg S T x ≠ T := by
  refine ⟨lift_off _ _, ?_⟩
  intro eq
  have same : liftPeg (omitPeg S T) x = omitPeg S T :=
    lift_inj _ (eq.trans (lift_omit S T ne.symm).symm)
  exact lift_off _ _ same

private theorem peg_cover {A : Fin 5} (st : S ≠ T) (off : A ≠ S ∧ A ≠ T) : ∃ x, peg S T x = A := by
  have ne : omitPeg S A ≠ omitPeg S T := by
    exact fun e => off.2 (omit_inj off.1 st.symm e)
  exact ⟨omitPeg (omitPeg S T) (omitPeg S A), by
    rw [peg, lift_omit _ _ ne, lift_omit _ _ off.1]⟩


def parts (S T : Fin 5) (e : Fin 6) (a b c : Nat) : List (Fin 5 × Nat) :=
  [(peg S T (raw e).1,a), (peg S T (raw e).2.1,b), (peg S T (raw e).2.2,c)]

private theorem parts_inj {e f : Fin 6} {a b c a' b' c' : Nat}
    (eq : parts S T e a b c = parts S T f a' b' c') :
    e = f ∧ a = a' ∧ b = b' ∧ c = c' := by
  simp only [parts, List.cons.injEq, Prod.mk.injEq, and_true] at eq
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,z,rfl⟩ := eq
  exact ⟨raw_inj e f (Prod.ext (peg_inj x) (Prod.ext (peg_inj y) (peg_inj z))),rfl,rfl,rfl⟩

private theorem parts_cover {A B C : Fin 5} (ne : S ≠ T)
    (safeA : A ≠ S ∧ A ≠ T) (safeB : B ≠ S ∧ B ≠ T) (safeC : C ≠ S ∧ C ≠ T)
    (distinct : [A,B,C].Nodup) :
    ∃ e : Fin 6, ∀ a b c, parts S T e a b c = [(A,a),(B,b),(C,c)] := by
  obtain ⟨x,rfl⟩ := peg_cover ne safeA
  obtain ⟨y,rfl⟩ := peg_cover ne safeB
  obtain ⟨z,rfl⟩ := peg_cover ne safeC
  have diff : [x,y,z].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true] at distinct ⊢
    exact ⟨fun h => distinct.1 (h.imp (congrArg _) (congrArg _)),
      fun h => distinct.2 (congrArg _ h)⟩
  obtain ⟨e,eq⟩ := raw_cover x y z diff
  exact ⟨e,fun _ _ _ => by simp only [parts,eq]⟩

private def Lengths (n t a b c : Nat) : Prop :=
  a+b+c+1 = n ∧ start 2 (t+1) ≤ a ∧ a ≤ start 2 (t+2) ∧
    start 1 (t+1) ≤ b ∧ b ≤ start 1 (t+2) ∧ t+1 ≤ c ∧ c ≤ t+2

private theorem parts_valid {a b c : Nat} (ne : S ≠ T)
    (bounds : Lengths n t a b c) (e : Fin 6) :
    Admissible 2 n t S T (parts S T e a b c) := by
  obtain ⟨total,ha,ka,hb,kb,hc,kc⟩ := bounds
  refine ⟨ne,rfl,?_,?_,?_,?_⟩
  · simp [parts, ← Nat.add_assoc, total]
  · have d := raw_nodup e
    simp only [parts, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true] at d ⊢
    exact ⟨fun h => d.1 (h.imp peg_inj peg_inj), fun h => d.2 (peg_inj h)⟩
  · intro x hx
    simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact peg_safe ne _
  · intro l x r eq
    match l with
    | [] =>
      simp only [parts, List.nil_append, List.cons.injEq] at eq
      rw [← eq.1, ← eq.2]
      exact ⟨ha,ka⟩
    | [_] =>
      simp only [parts, List.cons_append, List.nil_append, List.cons.injEq] at eq
      rw [← eq.2.1, ← eq.2.2]
      exact ⟨hb,kb⟩
    | [_,_] =>
      simp only [parts, List.cons_append, List.nil_append, List.cons.injEq] at eq
      rw [← eq.2.2.1, ← eq.2.2.2]
      simpa [start] using And.intro hc kc
    | _ :: _ :: _ :: _ => simp [parts] at eq


private theorem parts_exhaustive {ps : List (Fin 5 × Nat)}
    (h : Admissible 2 n t S T ps) :
    ∃ e a b c, Lengths n t a b c ∧ parts S T e a b c = ps := by
  have len := h.count
  obtain ⟨A,B,C,a,b,c,rfl⟩ :
      ∃ A B C a b c, ps = [(A,a),(B,b),(C,c)] := by
    match ps with
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at len
    | [(A,a),(B,b),(C,c)] => exact ⟨A,B,C,a,b,c,rfl⟩
  obtain ⟨e,eq⟩ := parts_cover (A := A) (B := B) (C := C) h.ne
    (h.safe (A,a) (by simp)) (h.safe (B,b) (by simp)) (h.safe (C,c) (by simp))
    h.distinct
  have ha : start 2 (t+1) ≤ a ∧ a ≤ start 2 (t+2) := h.sizes [] _ [_,_] rfl
  have hb : start 1 (t+1) ≤ b ∧ b ≤ start 1 (t+2) := h.sizes [(A,a)] _ [_] rfl
  have hc : start 0 (t+1) ≤ c ∧ c ≤ start 0 (t+2) := h.sizes [(A,a),(B,b)] _ [] rfl
  rw [start, start] at hc
  exact ⟨e,a,b,c,⟨by simpa [← Nat.add_assoc] using h.total,
    ha.1,ha.2,hb.1,hb.2,hc⟩,eq ..⟩

/-- First and past-the-last possible length of the middle column when
the last column has length c. Empty intervals are allowed. -/
def lower (n t c : Nat) : Nat :=
  max (start 1 (t+1)) (n - 1 - start 2 (t+2) - c)

def upper (n t c : Nat) : Nat :=
  min (start 1 (t+2) + 1) (n - start 2 (t+1) - c)

def choices (n t c : Nat) : Nat := upper n t c - lower n t c

def triples (n t : Nat) : Nat := choices n t (t+1) + choices n t (t+2)

private theorem choices_iff {a b c : Nat} :
    Lengths n t a b c ↔
      a = n-1-b-c ∧ (c = t+1 ∨ c = t+2) ∧
        lower n t c ≤ b ∧ b < upper n t c := by
  unfold Lengths lower upper
  omega

def row (n t : Nat) (i : Fin (triples n t)) : Nat × Nat :=
  if i.val < choices n t (t+1) then (lower n t (t+1) + i.val, t+1)
  else (lower n t (t+2) + (i.val - choices n t (t+1)), t+2)

private theorem row_valid (i : Fin (triples n t)) :
    Lengths n t (n-1-(row n t i).1-(row n t i).2) (row n t i).1 (row n t i).2 := by
  have room := i.isLt
  rw [choices_iff]
  unfold triples choices at room
  unfold row choices
  split <;> simp <;> omega

private theorem row_inj (i j : Fin (triples n t)) (eq : row n t i = row n t j) : i = j := by
  unfold row at eq
  split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

private theorem row_cover {a b c : Nat} (h : Lengths n t a b c) :
    ∃ i : Fin (triples n t), row n t i = (b,c) := by
  obtain ⟨_,cases,lo,hi⟩ := choices_iff.mp h
  rcases cases with rfl | rfl
  · refine ⟨⟨b-lower n t (t+1), by unfold triples choices; omega⟩,?_⟩
    unfold row choices
    rw [ite_eq_left (by simp only; omega)]
    simp [Nat.add_sub_of_le lo]
  · refine ⟨⟨choices n t (t+1) + (b-lower n t (t+2)), by unfold triples choices; omega⟩,?_⟩
    unfold row
    rw [ite_eq_right (by simp only; omega)]
    simp [Nat.add_sub_of_le lo]


def labels {k : Nat} (i : Fin (6*k)) : Fin 6 := ⟨i.val % 6, by omega⟩

def index {k : Nat} (i : Fin (6*k)) : Fin k := ⟨i.val / 6, by omega⟩

private def mixed {k : Nat} (e : Fin 6) (j : Fin k) : Fin (6*k) :=
  ⟨6*j.val + e.val, by omega⟩

private theorem recover {k : Nat} (e : Fin 6) (j : Fin k) :
    labels (mixed e j) = e ∧ index (mixed e j) = j := by
  constructor <;> apply Fin.ext <;> simp only [labels, mixed, index] <;> omega

/-- Every label order and every row is visited once. -/
def enumerate (n t : Nat) (S T : Fin 5)
    (i : Fin (6 * triples n t)) : List (Fin 5 × Nat) :=
  let r := row n t (index i)
  parts S T (labels i) (n-1-r.1-r.2) r.1 r.2

theorem codes (ne : S ≠ T) :
    Exactly (6 * triples n t) (Admissible 2 n t S T) := by
  refine ⟨enumerate n t S T, ?_, ?_⟩
  · intro i j eq
    obtain ⟨labelsEq,_,b,c⟩ := parts_inj eq
    have ix := row_inj (index i) (index j) (Prod.ext b c)
    have mod := congrArg Fin.val labelsEq
    have div := congrArg Fin.val ix
    simp only [labels,index] at mod div
    omega
  · intro ps
    constructor
    · intro valid
      obtain ⟨e,a,b,c,h,rfl⟩ := parts_exhaustive valid
      obtain ⟨j,eq⟩ := row_cover h
      refine ⟨mixed e j,?_⟩
      simp only [enumerate,(recover e j).1,(recover e j).2,eq,(choices_iff.mp h).1]
    · rintro ⟨i,rfl⟩
      exact parts_valid ne (row_valid (index i)) (labels i)

theorem triples98 : triples 98 5 = 16 := by
  simp [triples,choices,upper,lower,start]

theorem triples120 : triples 120 5 = 1 := by
  simp [triples,choices,upper,lower,start]

end Hanoi.Replay.CountFive
