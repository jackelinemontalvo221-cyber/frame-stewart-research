module

public import Main

@[expose] public section

/-!
# Five pegs through 120 disks

The general theorem is instantiated at level 7. The disks of ranks
0,...,a-1 form the first tower, then b disks form the second, then c
form the third. The only remaining disk is the pivot.
-/

namespace Hanoi.Replay.FivePegs
open Essential Propagation Budget Arranged Endpoints

set_option autoImplicit false

variable {n : Nat} {S T : Fin 5} {moves : List (Move n 5)}

/-- Three auxiliary pegs with the specified consecutive rank intervals.
Each equivalence ranges over every disk, including the pivot. -/
def Towers (S T : Fin 5) (board : Board n 5) (a b c : Nat) : Prop :=
  ∃ A B C : Fin 5, [A,B,C].Nodup ∧ (∀ Z, Z ∈ [A,B,C] ↔ Z ≠ S ∧ Z ≠ T) ∧
    (∀ d : Fin n, board d = A ↔ d.val < a) ∧
    (∀ d : Fin n, board d = B ↔ a ≤ d.val ∧ d.val < a+b) ∧
    (∀ d : Fin n, board d = C ↔ a+b ≤ d.val ∧ d.val < a+b+c)

theorem sizes {cs : List (Column n 5)} {board : Board n 5}
    (ord : Ordered cs n 5 board) (ex : Exact cs S T board) :
    ∃ a b c, Towers S T board a b c ∧ a+b+c = n-1 ∧
      56 ≤ a ∧ a ≤ 84 ∧ 21 ≤ b ∧ b ≤ 28 ∧ 6 ≤ c ∧ c ≤ 7 := by
  have ix : cs.map Column.index = [2,1,0] := ord.indices
  obtain ⟨A,B,C,rfl⟩ : ∃ A B C, cs = [A,B,C] := by
    match cs with
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at ix
    | [A,B,C] => exact ⟨A,B,C,rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ix
  have ha := (ord.columns A (by simp)).2.2.2
  have hb := (ord.columns B (by simp)).2.2.2
  have hc := (ord.columns C (by simp)).2.2.2
  rw [ix.1] at ha
  rw [ix.2.1] at hb
  rw [ix.2.2] at hc
  simp [start] at ha hb hc
  have count := congrArg List.length (Endpoints.ranks ord)
  simp only [List.length_map, List.length_range, listed, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_nil] at count
  refine ⟨A.disks.length, B.disks.length, C.disks.length, ?_, by omega,
    ha.1, ha.2, hb.1, hb.2, hc.1, hc.2⟩
  refine ⟨A.peg,B.peg,C.peg,ex.distinct,ex.pegs,?_,?_,?_⟩
  · intro d
    rw [← ex.fibres A (by simp), ex.interval [] A [B,C] rfl]
    simp [listed]
  · intro d
    rw [← ex.fibres B (by simp), ex.interval [A] B [C] rfl]
    simp [listed]
  · intro d
    rw [← ex.fibres C (by simp), ex.interval [A,B] C [] rfl]
    simp [listed]


/-- A condition on the original move list, with the three tower lengths
recorded in order of increasing disk rank. -/
def Center (S T : Fin 5) (moves : List (Move n 5)) (a b c : Nat) : Prop :=
  ∃ m left right, m.val+1 = n ∧ moves = left ++ (m,T) :: right ∧
    ¬ Visits left m ∧ ¬ Visits right m ∧ left.length = right.length ∧
    run (fun _ => S) left m = S ∧ Towers S T (run (fun _ => S) left) a b c

/-- Level seven has closed endpoints 84 and 120. -/
theorem levelSeven (lo : 84 ≤ n) (hi : n ≤ 120) (ne : S ≠ T)
    (legal : LegalPath (fun _ => S) moves) (finish : run (fun _ => S) moves = (fun _ => T))
    (length : moves.length = frameStewart 5 n) :
    ∃ a b c, Center S T moves a b c ∧ a+b+c = n-1 ∧
      56 ≤ a ∧ a ≤ 84 ∧ 21 ≤ b ∧ b ≤ 28 ∧ 6 ≤ c ∧ c ≤ 7 := by
  have low : start 2 7 ≤ n := by simpa [start] using lo
  have high : n ≤ start 2 (7+1) := by simpa [start] using hi
  obtain ⟨m,left,right,cs,last,split,before,after,equal,source,ord,ex⟩ :=
    Main.midpoint (by decide : 3 ≤ 7) low high ne legal finish length
  obtain ⟨a,b,c,towers,bounds⟩ := sizes ord ex
  exact ⟨a,b,c,⟨m,left,right,last,split,before,after,equal,source,towers⟩,bounds⟩

/-- In the range 98 through 120, the remaining two column lengths
tighten the lower bound for the first column to n-36. -/
theorem five_98_120 (lo : 98 ≤ n) (hi : n ≤ 120) (ne : S ≠ T)
    (legal : LegalPath (fun _ => S) moves) (finish : run (fun _ => S) moves = (fun _ => T))
    (length : moves.length = frameStewart 5 n) :
    ∃ a b c, Center S T moves a b c ∧ a+b+c = n-1 ∧
      n-36 ≤ a ∧ a ≤ min 84 (n-28) ∧ max 21 (n-92) ≤ b ∧ b ≤ 28 ∧
      max 6 (n-113) ≤ c ∧ c ≤ 7 := by
  obtain ⟨a,b,c,center,count,_,ha,hb,kb,hc,kc⟩ :=
    levelSeven (by omega) hi ne legal finish length
  exact ⟨a,b,c,center,count,by omega⟩

theorem five_98 {moves : List (Move 98 5)} (ne : S ≠ T)
    (legal : LegalPath (fun _ => S) moves) (finish : run (fun _ => S) moves = (fun _ => T))
    (length : moves.length = frameStewart 5 98) :
    ∃ a b c, Center S T moves a b c ∧ a+b+c = 97 ∧
      62 ≤ a ∧ a ≤ 70 ∧ 21 ≤ b ∧ b ≤ 28 ∧ 6 ≤ c ∧ c ≤ 7 :=
  five_98_120 (by decide) (by decide) ne legal finish length

/-- At the right endpoint all three lengths are forced. -/
theorem five_120 {moves : List (Move 120 5)} (ne : S ≠ T)
    (legal : LegalPath (fun _ => S) moves) (finish : run (fun _ => S) moves = (fun _ => T))
    (length : moves.length = frameStewart 5 120) :
    Center S T moves 84 28 7 := by
  obtain ⟨a,b,c,center,count,_,ha,_,hb,_,hc⟩ :=
    levelSeven (by decide) (by decide) ne legal finish length
  rwa [show a = 84 by omega, show b = 28 by omega, show c = 7 by omega] at center

end Hanoi.Replay.FivePegs
