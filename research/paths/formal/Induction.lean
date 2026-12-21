module

public import Gather
public import Joining
public import Lift
public import Father
public import Base

@[expose] public section

/-!
# Double induction for arbitrary numbers of pegs

A higher projection initially satisfies only the reverse clipping bound.
It is not assumed to be a shortest tower half. The certificate for a
tight half therefore provides the active suffix and the observation
prefix unconditionally. Only after the first group has settled do we
apply its conditional conclusion about the actual board.
-/

namespace Hanoi.Replay.Global
open Essential Propagation FirstSplit Metric Coverage Bridge Joining Father

set_option autoImplicit false

variable {n i t r k : Nat}

theorem enough {j : Nat} (ht : 2 ≤ t) (lo : start j t ≤ n) : j+2 ≤ n := by
  obtain ⟨s,eq⟩ := Nat.exists_eq_add_of_le ht
  subst t
  induction s with
  | zero => rw [← Base.startTwo j]; exact lo
  | succ s ih =>
    rw [show 2+s.succ = (2+s)+1 by omega,next_start] at lo
    exact ih (by omega) (by omega)

def Certificate (i t : Nat) (P X : Fin (i+3)) (m : Fin n)
    (xs : List (Move n (i+3))) : Prop :=
  let w := tower P X m xs
  ∃ a V, a < w.length ∧ Active i n (fun _ => True) w a V ∧
    Pattern (read (w.take (a+1))) (fun _ => True) P (2^(t-3)-1) 0 (a+1) ∧
    (MetricHalf i P X m xs → Shape i t P X m xs ∧
        Full (read w) (fun _ => True) a w.length)

def Row (i t : Nat) : Prop :=
  ∀ {n : Nat} {P X : Fin (i+3)} {m : Fin n} {xs : List (Move n (i+3))},
    Half i P X m xs → start i t ≤ n → n ≤ start i (t+1) → Certificate i t P X m xs

theorem base (ht : 3 ≤ t) : Row 0 t := by
  intro n P X m xs h lo hi
  obtain ⟨a, V, lt, active, seen, full⟩ := Base.tight h ht lo hi
  refine ⟨a,V,lt,active,seen,fun metric =>
    ⟨⟨Base.pattern metric (by omega) lo hi,?_⟩, full metric.cost⟩⟩
  intro _
  apply Base.ordered metric (t := t-2)
  · rw [show t-2+2 = t by omega]
    exact lo
  · rw [show t-2+3 = t+1 by omega]
    exact hi

section Joint

variable {P X Y : Fin (i+4)} {m d : Fin (r+k)}
  {xs pre tail A B zs : List (Move (r+k) (i+4))}
  {a : Move (r+k) (i+4)} {c : Board (r+k) (i+4)} {b : Nat} {U : Word (i+4)}

/-- The conclusion at the timed inner boundary. The first part is the
physical outer configuration before the full tower pivot. The second
part is the absence of later moves on the original path, not just on
some freely re-ordered replay. -/
theorem settle (previous : Level (i+1) (t-1)) (ht : 3 ≤ t)
    (lo : start (i+1) t ≤ r+k) (hi : r+k ≤ start (i+1) (t+1))
    (h : Half (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (size : r = d.val+1)
    (w : Joint i (r+k) r b P X Y m d xs pre tail A a B c zs U)
    (act : Active i k (Others Y) (innerWord r P X m xs) b U) (off : Avoids Y U)
    (seen : Pattern (read ((innerWord r P X m xs).take (b+1))) (Others Y)
      P (2^(t-3)-1) 0 (b+1))
    (metric : MetricHalf (i+1) P X m xs) :
    (∀ l : Fin (r+k), l.val < r → run (fun _ => P) xs l = Y) ∧
    (t = 3 ∨ ∀ l : Fin (r+k), l.val < r → ¬ Visits (a::B) l) := by
  have big := enough (by omega : 2 ≤ t) (cells ht lo hi cut size).2.2.1
  have stage := w.stage h cut size (enough (by omega) lo) metric.cost
    (by simpa only [Nat.add_sub_cancel_left] using act) off
  have eq := w.interval
  have original := h.legal
  rw [cut_eq cut, eq] at original
  have legal : LegalPath (initial P pre) (A ++ [a]) :=
    (legalPath_append ..).mpr
      ⟨((legalPath_append ..).mp ((legalPath_append ..).mp original).2).1,
       ((legalPath_append ..).mp ((legalPath_append ..).mp original).2).2.1,trivial⟩
  obtain ⟨wordEq,len,_,same⟩ := observe (ys := B) w.inner w.clock
  rw [high_eq cut size,eq,← wordEq,← len] at seen
  have found := GatherStage.settled ht lo hi big stage legal w.trace.agree seen
    (fun ht4 => Father.layout previous ht4 lo hi h cut size w.trace.agree)
  have actual := GatherStage.originalAt w.trace same found
  constructor
  · intro l small
    have finish := (actual l small).1
    rw [← eq,initial,← run_append,← cut_eq cut,run_append] at finish
    have ne : l ≠ m := by have := cut.below; omega
    simpa [run,place,ne] using finish
  · by_cases low : t = 3
    · exact .inl low
    · exact .inr (fun l small => (actual l small).2 (by omega))

end Joint


theorem extend {P X Y : Fin (i+4)} {m d : Fin (r+k)}
    {xs pre tail : List (Move (r+k) (i+4))}
    (previous : Level (i+1) (t-1)) (row : Row i t) (ht : 3 ≤ t)
    (h : Half (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (size : r = d.val+1)
    (lo : start (i+1) t ≤ r+k) (hi : r+k ≤ start (i+1) (t+1)) :
    Certificate (i+1) t P X m xs := by
  obtain ⟨_,_,innerLo,innerHi⟩ := cells ht lo hi cut size
  obtain ⟨j,ys,inner⟩ := cut.upperHalf h size
  obtain ⟨b,V,lt,active,pattern,inside⟩ := row inner.half innerLo innerHi
  obtain ⟨U,act,off⟩ := Lift.active inner active
  have seen := Lift.pattern inner cut.source.symm pattern
  have alignedLength : b < (innerWord r P X m xs).length := by
    rw [innerWord,← inner.fullWord,List.length_map]
    exact lt
  obtain ⟨A,a,B,c,zs,w⟩ := Joining.make (j := b) (U := U) h cut size alignedLength
    (by simpa only [Nat.add_sub_cancel_left,innerWord] using act)
  have len : pre.length < (tower P X m xs).length := by
    rw [tower,length_word,cut.eq]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  refine ⟨pre.length, _, len, w.witness, Father.early previous ht lo hi h cut size, ?_⟩
  intro metric
  obtain ⟨home,stop⟩ := settle previous ht lo hi h cut size w act off seen metric
  apply Father.grow previous ht lo hi metric cut size inner home w.interval w.inner stop
  intro cost
  obtain ⟨shape,final⟩ := inside cost
  refine ⟨shape,?_⟩
  rw [show (high r (run (fun _ => P) pre) A).length = b from w.clock]
  exact Lift.fullEnd inner final

theorem rows (ht : 3 ≤ t) (previous : ∀ i, Level i (t-1)) (i : Nat) :
    Row i t := by
  induction i with
  | zero => exact base ht
  | succ i row =>
    intro n P X m xs h lo hi
    have enoughDisks := enough (by omega) lo
    obtain ⟨d,Y,pre,tail,cut⟩ := h.firstCut (by have := h.last; omega)
    -- Split n using an independent natural, to avoid rewriting d : Fin n.
    have room : ∃ r k, n = r + k ∧ r = d.val+1 :=
      ⟨d.val+1,n-(d.val+1),by omega,rfl⟩
    obtain ⟨r,k,eq,size⟩ := room
    subst n
    exact extend (previous (i+1)) row ht h cut size lo hi

/-- Every optimal tower half has a complete-pair pattern. At level three
and above its occupied pegs bear consecutive intervals of disk ranks. -/
theorem levels {t : Nat} (ht : 2 ≤ t) (i : Nat) : Level i t := by
  obtain ⟨h,eq⟩ := Nat.exists_eq_add_of_le ht
  subst t
  induction h generalizing i with
  | zero =>
    intro n P X m xs h lo hi
    exact ⟨Base.initial h lo hi, fun z => by omega⟩
  | succ h ih =>
    intro n P X m xs a lo hi
    have level : 3 ≤ 2+h.succ := by omega
    have prev : ∀ j, Level j (2+h.succ-1) := fun j => ih j (by omega)
    have tight := FirstSplit.ofShortest a.last a.idle a.legal (enough ht lo) a.value
    obtain ⟨_,_,_,_,_,done⟩ := rows level prev i tight lo hi
    exact (done a).1




end Hanoi.Replay.Global
