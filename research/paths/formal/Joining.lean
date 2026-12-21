module

public import Bridge

@[expose] public section

/-!
# Joining a tight tower split to an active subsequence of its inner projection

The action a at the new boundary belongs to the observation prefix (where
its two pegs are clear) and to the replay suffix. It is an inner action,
hence the replay neither loses nor duplicates an outer move there.
-/

namespace Hanoi.Replay.Joining
open Essential Propagation FirstSplit Bridge Coverage

set_option autoImplicit false

variable {i n u j : Nat} {P X Y : Fin (i+4)} {m d : Fin n}
  {xs pre tail : List (Move n (i+4))} {U : Word (i+4)}

abbrev initial (P : Fin (i+4)) (pre : List (Move n (i+4))) : Board n (i+4) :=
  run (fun _ => P) pre

abbrev rest (d m : Fin n) (Y X : Fin (i+4)) (tail : List (Move n (i+4))) :=
  (d,Y) :: (tail ++ [(m,X)])

abbrev tower (P X : Fin (i+3)) (m : Fin n) (xs : List (Move n (i+3))) :=
  word (fun _ => P) (xs ++ [(m,X)])

abbrev innerWord (u : Nat) (P X : Fin (i+4)) (m : Fin n) (xs : List (Move n (i+4))) :=
  high u (fun _ => P) (xs ++ [(m,X)])

theorem cut_eq (cut : Cut i P X Y m d xs pre tail) :
    xs ++ [(m,X)] = pre ++ rest d m Y X tail := by
  rw [cut.eq, List.append_assoc, List.cons_append]

theorem high_eq (cut : Cut i P X Y m d xs pre tail) (size : u = d.val+1) :
    innerWord u P X m xs = high u (initial P pre) (rest d m Y X tail) := by
  have idle : high u (fun _ => P) pre = [] := by
    apply high_idle
    rintro l ge ⟨a,ha,rfl⟩
    have := cut.early a ha
    omega
  rw [innerWord, cut_eq cut, high_append, idle, List.nil_append]

theorem start_off (h : Half (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (size : u = d.val+1) (z : Fin n) (small : z.val < u) : initial P pre z ≠ Y := by
  have legal := h.legal
  rw [cut_eq cut] at legal
  have step : Legal (initial P pre) (d,Y) := ((legalPath_append ..).mp legal).2.1
  by_cases eq : z = d
  · subst z
    exact step.1
  · exact (step.2 z (show z < d by omega)).2

theorem final_d (cut : Cut i P X Y m d xs pre tail) :
    run (initial P pre) (rest d m Y X tail) d = Y := by
  have ne : m ≠ d := Fin.ne_of_gt cut.below
  have fixed : ¬ Visits (tail ++ [(m,X)]) d := by
    rw [visits_append]
    rintro (v | v)
    · exact cut.idle v
    · simp [Visits,ne] at v
  rw [rest,run,run_stationary _ d _ (fun a ha e => fixed ⟨a, ha, e⟩)]
  simp [place]

theorem remainder (cut : Cut i P X Y m d xs pre tail) (size : u = d.val+1) :
    GrosuCut.Covers u (rest d m Y X tail) := by
  intro l small
  change Visits (((d,Y) :: tail) ++ [(m,X)]) l
  exact (visits_append ..).mpr (.inl (cut.cover l (by omega)))

/-- The first group pivot is still included in the replay, while the
initial observation prefix contains all of the first inner tower's half. -/
structure Joint (i n u j : Nat) (P X Y : Fin (i+4)) (m d : Fin n)
    (xs pre tail A : List (Move n (i+4))) (a : Move n (i+4))
    (B : List (Move n (i+4))) (c : Board n (i+4)) (zs : List (Move n (i+4)))
    (U : Word (i+4)) : Prop where
  interval : rest d m Y X tail = A ++ a :: B
  inner : u ≤ a.1.val
  clock : (high u (initial P pre) A).length = j
  trace : Spliced u (initial P pre) c A (a :: B) zs U
  witness : Active (i+1) n (fun _ => True) (tower P X m xs) pre.length
    (word c (outer u A ++ zs))


theorem make (h : Half (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (size : u = d.val+1) (lt : j < (innerWord u P X m xs).length)
    (act : Active i (n-u) (Others Y) (innerWord u P X m xs) j U) :
    ∃ A a B c zs, Joint i n u j P X Y m d xs pre tail A a B c zs U := by
  have full := h.legal
  rw [cut_eq cut] at full
  have valid : LegalPath (initial P pre) (rest d m Y X tail) :=
    ((legalPath_append ..).mp full).2
  rw [high_eq cut size] at lt
  obtain ⟨A,a,B,split,len,big⟩ := split_high lt
  have view := high_eq cut size
  rw [split] at view valid
  have choose := act.sub
  rw [view,(observe (ys := B) big len).2.2.1] at choose
  obtain ⟨c,zs,sp⟩ := splice_exists (r := u) (by omega) valid act.play choose
  refine ⟨A,a,B,c,zs,split,big,len,sp,?_,?_,?_,?_⟩
  · exact ⟨c, outer u A ++ zs, sp.legal, sp.active (split ▸ remainder cut size),rfl⟩
  · rw [tower,cut_eq cut,word_append _ pre, ← length_word (fun _ => P) pre,
      List.drop_left, split]
    exact sp.sub
  · intro Z _
    by_cases eq : Z = Y
    · subst Z
      have hit := final_d cut
      rw [split, ← sp.endpoints d (by omega)] at hit
      intro avoid
      apply avoid.stays (i := d)
      · rw [sp.agree d (by omega)]
        exact start_off h cut size d (by omega)
      · rw [← hit]
        exact AtPeg.final ..
    · exact sp.covers_all act.cover Z eq
  · apply price_up (u := u) (l := pre.length) act
    · rw [size]; exact cut.price
    · rw [size]; exact cut.split
    · have receipt := sp.price
      rw [view, tower, length_word, cut_eq cut, split]
      simp only [List.length_append] at receipt ⊢
      omega

variable {A B zs : List (Move n (i+4))} {a : Move n (i+4)} {c : Board n (i+4)}

theorem Joint.stage
    (w : Joint i n u j P X Y m d xs pre tail A a B c zs U)
    (h : Half (i+1) P X m xs) (cut : Cut i P X Y m d xs pre tail)
    (size : u = d.val+1) (large : i+3 ≤ n) (price : distance (i+1) n = 2*xs.length+1)
    (act : Active i (n-u) (Others Y) (innerWord u P X m xs) j U)
    (off : Avoids Y U) :
    Parity.Stage u Y c [] (outer u (A++[a])) zs := by
  rw [(observe (ys := B) w.inner w.clock).2.2.2]
  apply asStage w.trace _ (start_off h cut size) off act.cover
  · apply cheapest w.witness large _ rfl
    rw [tower,length_word,List.length_append,List.length_cons]
    simp only [List.length_nil]
    omega
  · rw [← w.interval]
    exact remainder cut size




end Hanoi.Replay.Joining
