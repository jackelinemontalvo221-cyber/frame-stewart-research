module

public import Short

@[expose] public section

/-!
# A criterion for the given board, with no level parameter

The two branches meet at start i 3. Up to that size we use the short
criterion. Above it we use the consecutive labelled column test. In
both branches the board includes the largest disk on S immediately
before its unique move to T. The empty tower is treated separately.
-/

namespace Hanoi.Replay.Classification
open Essential Propagation Arranged Endpoints Converse Positions

set_option autoImplicit false

variable {n i t : Nat} {S T : Fin (i+3)} {m : Fin n} {c : Board n (i+3)}

/-- A prescribed consecutive arrangement with the largest disk on S
is realized by an actual minimum-length transfer. -/
theorem realize (last : m.val+1=n) (ne : S ≠ T) (level : 1 ≤ t) (source : c m = S)
    {cs : List (Budget.Column n (i+3))} (ord : Ordered cs n t c)
    (ex : Exact cs S T c) : Midpoint S T c := by
  have adm := Admissible.ofExact ne (by omega) ord ex
  obtain ⟨left,right,ds,h,ord',ex',eq,leg,finish,length⟩ := realized adm level last
  have board := (sameCodes ord' ex' ord ex last h.source source).mp eq
  refine ⟨_,leg,finish,length,?_⟩
  rw [length,h.value,show (2*left.length+1)/2=left.length by omega,List.take_left]
  exact board

/-- The characterization at a specified higher level. It includes both
closed endpoints. -/
theorem atLevel (last : m.val+1=n) (ne : S ≠ T) (level : 1 ≤ t)
    (lo : start i (t+2) ≤ n) (hi : n ≤ start i (t+3)) :
    Midpoint S T c ↔ c m = S ∧ ∃ cs, Ordered cs n t c ∧ Exact cs S T c := by
  refine ⟨?_,fun ⟨source,_,ord,ex⟩ => realize last ne level source ord ex⟩
  rintro ⟨moves,legal,finish,length,rfl⟩
  obtain ⟨d,left,right,cs,endAt,split,_,_,equal,source,ord,ex⟩ :=
    Main.midpoint (by omega : 3 ≤ t+2) lo hi ne legal finish length
  have take : moves.take (moves.length/2) = left := by
    rw [show moves.length/2=left.length by
      rw [split,List.length_append,List.length_cons]; omega,split,List.take_left]
  rw [take,show m=d by omega]
  rw [Nat.add_sub_cancel] at ord
  exact ⟨source,cs,ord,ex⟩

/-- A condition using only the board, the peg labels, and integer
parameters. The existential level can be found by successive starts. -/
def Test (S T : Fin (i+3)) (c : Board n (i+3)) : Prop :=
  n = 0 ∨ ∃ m, m.val+1 = n ∧
    if n ≤ start i 3 then Short.Criterion S T m c
    else c m = S ∧ ∃ t, 1 ≤ t ∧ start i (t+2) ≤ n ∧ n ≤ start i (t+3) ∧
      ∃ cs, Ordered cs n t c ∧ Exact cs S T c

theorem classify (ne : S ≠ T) : Midpoint S T c ↔ Test S T c := by
  by_cases empty : n = 0
  · subst n
    refine ⟨fun _ => .inl rfl,fun _ => ?_⟩
    obtain ⟨moves,leg,finish,len⟩ := (frame_stewart_exact (i+3) 0 (by omega) S T ne).1
    exact ⟨moves,leg,finish,len,funext (fun d => Fin.elim0 d)⟩
  have short : start i 2 ≤ start i 3 := by rw [next_start i 2]; omega
  have leading (large : ¬ n ≤ start i 3) :
      ∃ t, 1 ≤ t ∧ start i (t+2) ≤ n ∧ n ≤ start i (t+3) := by
    obtain ⟨t,e,eq,room⟩ := General.cell_exists i n (by omega)
    have hi : n ≤ start i (t+3) := by rw [next_start i (t+2)]; omega
    have pos : 1 ≤ t := by
      by_cases zero : t = 0
      · subst t
        exact (large hi).elim
      omega
    exact ⟨t,pos,by omega,hi⟩
  constructor
  · intro actual
    let m : Fin n := ⟨n-1,by omega⟩
    have last : m.val+1=n := by simp only [m]; omega
    refine .inr ⟨m,last,?_⟩
    split
    next hi => exact (Short.criterion last ne hi).mp actual
    next large =>
      obtain ⟨t,level,lo,hi⟩ := leading large
      obtain ⟨source,columns⟩ := (atLevel last ne level lo hi).mp actual
      exact ⟨source,t,level,lo,hi,columns⟩
  · rintro (zero | ⟨m,last,h⟩)
    · contradiction
    split at h
    next hi => exact (Short.criterion last ne hi).mpr h
    next =>
      obtain ⟨source,t,level,_,_,cs,ord,ex⟩ := h
      exact realize last ne level source ord ex

end Hanoi.Replay.Classification
