module

public import Coverage
public import FirstSplit

@[expose] public section

/-!
# Keeping the exact outer moves in a replay

The inner witness may use different disk labels and orientations. All
outer moves must be retained with the same labels, endpoints and order.
Both facts are needed to transfer a statement about the clipped path
back to the actual tower path. See the upstream substitution argument
in HanoiReplay for the legality lemmas for the two parts of a stack.
-/

namespace Hanoi.Replay.Bridge
open Essential Coverage Parity

set_option autoImplicit false

variable {n p r k : Nat} {Y : Fin p}

theorem outer_append (r : Nat) (xs ys : List (Move n p)) :
    outer r (xs ++ ys) = outer r xs ++ outer r ys := by
  simp [outer]

theorem visits_outer {i : Fin n} (small : i.val < r) (xs : List (Move n p)) :
    Visits (outer r xs) i ↔ Visits xs i := by
  constructor
  · rintro ⟨x,h,e⟩
    exact ⟨x, (List.mem_filter.mp h).1, e⟩
  · rintro ⟨x,h,e⟩
    exact ⟨x, List.mem_filter.mpr ⟨h, by simp [e,small]⟩, e⟩

theorem two_lengths (d : Board n p) (xs : List (Move n p)) :
    (outer r xs).length + (high r d xs).length = xs.length := by
  induction xs generalizing d with
  | nil => rfl
  | cons a xs ih =>
    have last := ih (place d a.1 a.2)
    by_cases h : a.1.val < r
    · rw [show outer r (a :: xs) = a :: outer r xs by simp [outer,h]]
      simp only [high, h, ite_true, List.length_cons]
      omega
    · rw [show outer r (a :: xs) = outer r xs by simp [outer,h]]
      simp only [high, h, ite_false, List.length_cons]
      omega

theorem aligned {i : Fin n} (small : i.val < r)
    {c d : Board n p} (agree : c i = d i) (xs : List (Move n p)) :
    run c (outer r xs) i = run d xs i := by
  induction xs generalizing c d with
  | nil => exact agree
  | cons a xs ih =>
    by_cases h : a.1.val < r
    · rw [show outer r (a :: xs) = a :: outer r xs by simp [outer,h], run, run]
      apply ih
      by_cases he : i = a.1 <;> simp [place,he,agree]
    · rw [show outer r (a :: xs) = outer r xs by simp [outer,h], run]
      exact ih (by simp [place, show i ≠ a.1 by omega, agree])

theorem align_two {c d : Board n p} {xs ys : List (Move n p)} {i : Fin n}
    (small : i.val < r) (agree : c i = d i) (eq : outer r xs = outer r ys) :
    run c xs i = run d ys i := by
  rw [← aligned small (rfl : c i = c i) xs, eq, aligned small agree]

/-- A replay tracks the disk identities below r and the entire undirected
edge word above r. It also records inclusion in the uncut edge word. -/
structure Trace (r k : Nat) (c : Board r p) (d v : Board k p)
    (xs : List (Move (r+k) p)) (ys : List (Move k p)) (zs : List (Move (r+k) p)) : Prop where
  legal : LegalPath (stack c v) zs
  low : outer r zs = outer r xs
  into : (word (stack c v) zs).Sublist (word (stack c d) xs)
  above : high r (stack c v) zs = word v ys
  hits : ∀ i, Visits ys i → Visits zs (Fin.natAdd r i)

theorem weave (c : Board r p) (d v : Board k p)
    (xs : List (Move (r+k) p)) (ys : List (Move k p))
    (leg : LegalPath (stack c d) xs) (valid : LegalPath v ys)
    (emb : (word v ys).Sublist (high r (stack c d) xs)) :
    ∃ zs, Trace r k c d v xs ys zs := by
  induction xs generalizing c d v ys with
  | nil =>
    have h := emb.length_le
    simp [high] at h
    subst ys
    exact ⟨[],trivial,rfl,.refl _,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,B⟩ := a
    rw [LegalPath] at leg
    induction i using Fin.addCases with
    | left i =>
      rw [legal_left, place_left] at leg
      simp [high,place_left] at emb
      obtain ⟨zs,tr⟩ := ih _ _ _ _ leg.2 valid emb
      refine ⟨(i.castAdd k,B) :: zs,?_,?_,?_,?_,?_⟩
      · rw [LegalPath, legal_left, place_left]
        exact ⟨leg.1,tr.legal⟩
      · simpa [outer] using tr.low
      · simp only [word,stack_left,place_left]
        exact .cons_cons _ tr.into
      · simpa [high,place_left] using tr.above
      · exact fun z h => (visits_cons ..).mpr (.inr (tr.hits z h))
    | right i =>
      rw [legal_right,place_right] at leg
      have big : ¬(Fin.natAdd r i).val < r := by simp
      simp only [high, big, ite_false, place_right, stack_right] at emb
      rcases List.sublist_cons_iff.mp emb with skip | ⟨us,eq,rest⟩
      · obtain ⟨zs,tr⟩ := ih _ _ _ _ leg.2 valid skip
        refine ⟨zs,tr.legal,?_,?_,tr.above,tr.hits⟩
        · simpa [outer,big] using tr.low
        · simp only [word,place_right]
          exact .cons _ tr.into
      · cases ys with
        | nil => simp [word] at eq
        | cons y ys =>
          obtain ⟨j,C⟩ := y
          simp only [word, List.cons.injEq] at eq
          rw [← eq.2] at rest
          obtain ⟨zs,tr⟩ := ih _ _ _ _ leg.2 valid.2 rest
          have big' : ¬(Fin.natAdd r j).val < r := by simp
          refine ⟨(Fin.natAdd r j,C) :: zs,?_,?_,?_,?_,?_⟩
          · rw [LegalPath,legal_right,place_right]
            exact ⟨⟨valid.1,fun z => edge_clear eq.1.symm (leg.1.2 z)⟩,tr.legal⟩
          · simpa [outer,big,big'] using tr.low
          · simp only [word,stack_right,place_right,eq.1]
            exact .cons_cons _ tr.into
          · simp only [high, big', ite_false, place_right, stack_right, word, tr.above]
          · intro z h
            rcases (visits_cons ..).mp h with same | seen
            · exact (visits_cons ..).mpr (.inl (congrArg (Fin.natAdd r) same))
            · exact (visits_cons ..).mpr (.inr (tr.hits z seen))


/-- On a physical peg set P, all of whose members are observed, an
all-active subsequence omits the first a letters and meets the sharp
cost bound. The peg count in the bound is i+3, independent of p. -/
structure Active (i n : Nat) (P : Pegs p) (w : Word p) (a : Nat) (V : Word p) : Prop where
  play : Plays n V
  sub : V.Sublist (w.drop a)
  cover : ∀ Z, P Z → ¬ Avoids Z V
  price : 4 * V.length + Propagation.distance i n ≤ 4 * w.length + (2*i+3)

/-- The low prefix has the same high positions as at the beginning.
This is the portion where all inner motions are observations only. -/
theorem outer_prefix (c : Board r p) (d v : Board k p) (xs : List (Move (r+k) p))
    (leg : LegalPath (stack c d) xs) :
    LegalPath (stack c v) (outer r xs) ∧
    run (stack c v) (outer r xs) = stack (lower (r := r) (run (stack c d) xs)) v ∧
    (word (stack c v) (outer r xs)).Sublist (word (stack c d) xs) := by
  induction xs generalizing c d with
  | nil =>
    have id : lower (r := r) (stack c d) = c := by ext i; simp [lower]
    exact ⟨trivial,by simp [run,outer,id],.refl _⟩
  | cons a xs ih =>
    obtain ⟨i,B⟩ := a
    rw [LegalPath] at leg
    induction i using Fin.addCases with
    | left i =>
      rw [legal_left,place_left] at leg
      obtain ⟨ok,finish,sub⟩ := ih _ _ leg.2
      rw [show outer r ((i.castAdd k,B) :: xs) = (i.castAdd k,B)::outer r xs by simp [outer]]
      simp only [word, run, LegalPath, legal_left, stack_left, place_left]
      exact ⟨⟨leg.1,ok⟩,finish,.cons_cons _ sub⟩
    | right i =>
      rw [place_right] at leg
      obtain ⟨ok,finish,sub⟩ := ih _ _ leg.2
      rw [show outer r ((Fin.natAdd r i,B) :: xs) = outer r xs by simp [outer]]
      simp only [word, run, place_right]
      exact ⟨ok,finish,.cons _ sub⟩

theorem outer_idem (r : Nat) (xs : List (Move n p)) :
    outer r (outer r xs) = outer r xs := by
  simp [outer,List.filter_filter]

theorem above_outer (r : Nat) (c : Board n p) (xs : List (Move n p)) :
    high r c (outer r xs) = [] := by
  apply high_idle
  intro i hi h
  obtain ⟨m,mem,eq⟩ := h
  have ok : m.1.val < r := of_decide_eq_true (List.mem_filter.mp mem).2
  omega

theorem low_steps {a : Move n p} {xs : List (Move n p)} (h : a ∈ outer r xs) :
    a.1.val < r := of_decide_eq_true (List.mem_filter.mp h).2


/-- Outer position agreement is enough to replay a full inner witness
after a prescribed number of ignored inner observations. The input and
the output are on the same number of disks. -/
structure Spliced (r : Nat) (d c : Board n p) (xs ys zs : List (Move n p))
    (v : Word p) : Prop where
  agree : ∀ i : Fin n, i.val < r → c i = d i
  legal : LegalPath c (outer r xs ++ zs)
  go : ∀ i, r ≤ i.val → Visits zs i
  low : outer r zs = outer r ys
  inner : high r (run c (outer r xs)) zs = v
  sub : (word c (outer r xs ++ zs)).Sublist (word d (xs ++ ys))

theorem splice_exists {d : Board n p} {xs ys : List (Move n p)} {V : Word p}
    (size : r ≤ n) (leg : LegalPath d (xs ++ ys))
    (play : Plays (n-r) V) (sub : V.Sublist (high r (run d xs) ys)) :
    ∃ c zs, Spliced r d c xs ys zs V := by
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le size
  subst n
  rw [Nat.add_sub_cancel_left] at play
  obtain ⟨v,vs,ok,seen,rfl⟩ := play
  obtain ⟨p1,p2⟩ := (legalPath_append ..).mp leg
  let c := stack (lower (r := r) d) v
  have agree : ∀ i : Fin (r+k), i.val < r → c i = d i := by
    intro i h
    induction i using Fin.addCases with
    | left i => simp [c,lower]
    | right i => simp at h; omega
  have one := outer_prefix (lower (r := r) d) (upper d) v xs
    (by rwa [stack_lower_upper])
  rw [stack_lower_upper] at one
  obtain ⟨legal, align, inc⟩ := one
  have two := weave (lower (r := r) (run d xs)) (upper (run d xs)) v ys vs
    (by rwa [stack_lower_upper]) ok (by rwa [stack_lower_upper])
  obtain ⟨zs,tr⟩ := two
  refine ⟨c,zs,agree,?_,?_,tr.low,?_,?_⟩
  · apply (legalPath_append ..).mpr
    refine ⟨legal,?_⟩
    rw [show run c (outer r xs) = _ from align]
    exact tr.legal
  · intro i h
    induction i using Fin.addCases with
    | left i => simp at h; omega
    | right i => exact tr.hits i (seen i)
  · rw [show run c (outer r xs) = _ from align]
    exact tr.above
  · rw [word_append,word_append d,show run c (outer r xs) = _ from align]
    have ins := tr.into
    rw [stack_lower_upper] at ins
    exact inc.append ins

variable {d c0 : Board n p} {xs ys zs : List (Move n p)} {V : Word p}

theorem Spliced.active (sp : Spliced r d c0 xs ys zs V)
    (covered : GrosuCut.Covers r (xs ++ ys)) : ∀ i, Visits (outer r xs ++ zs) i := by
  intro i
  by_cases h : i.val < r
  · rw [← visits_outer h, outer_append, outer_idem, sp.low, ← outer_append, visits_outer h]
    exact covered i h
  · exact (visits_append ..).mpr (.inr (sp.go _ (Nat.le_of_not_lt h)))

theorem Spliced.endpoints (sp : Spliced r d c0 xs ys zs V) (i : Fin n) (h : i.val < r) :
    run c0 (outer r xs ++ zs) i = run d (xs ++ ys) i := by
  apply align_two h (sp.agree i h)
  rw [outer_append, outer_idem, sp.low, ← outer_append]

theorem Spliced.price (sp : Spliced r d c0 xs ys zs V) :
    (outer r xs ++ zs).length + (high r d (xs ++ ys)).length =
       (xs ++ ys).length + V.length := by
  have cost := two_lengths (r := r) d (xs ++ ys)
  have spent := two_lengths (r := r) c0 (outer r xs ++ zs)
  rw [outer_append, outer_idem, sp.low, high_append, above_outer,
      List.nil_append, sp.inner] at spent
  rw [outer_append] at cost
  omega


theorem split_high {t : Nat} {us : List (Move n p)}
    (valid : t < (high r d us).length) :
    ∃ xs a ys, us = xs ++ a :: ys ∧
      (high r d xs).length = t ∧ r ≤ a.1.val := by
  induction us generalizing d t with
  | nil => simp [high] at valid
  | cons a us ih =>
    rw [high] at valid
    by_cases ha : a.1.val < r
    · rw [ite_eq_left ha] at valid
      obtain ⟨l,m,s,eq,len,hi⟩ := ih valid
      exact ⟨a::l,m,s,by rw [eq,List.cons_append],by rw [high,ite_eq_left ha,len],hi⟩
    rw [ite_eq_right ha] at valid
    cases t with
    | zero => exact ⟨[],a,us,rfl,rfl,Nat.le_of_not_lt ha⟩
    | succ t =>
      rw [List.length_cons] at valid
      obtain ⟨l,m,s,eq,len,hi⟩ := ih (Nat.lt_of_succ_lt_succ valid)
      exact ⟨a::l,m,s,by rw [eq,List.cons_append],
        by rw [high,ite_eq_right ha,List.length_cons,len],hi⟩

theorem observe {t : Nat} {a : Move n p} (hi : r ≤ a.1.val)
    (nt : (high r d xs).length = t) :
    high r d (xs ++ [a]) = (high r d (xs ++ a::ys)).take (t+1) ∧
    (high r d (xs ++ [a])).length = t+1 ∧
    (high r d (xs ++ a::ys)).drop t = high r (run d xs) (a::ys) ∧
    outer r (xs ++ [a]) = outer r xs := by
  subst t
  have ne : ¬a.1.val < r := Nat.not_lt.mpr hi
  rw [high_append,high_append]
  simp only [high,ne,ite_false,List.length_append,List.length_cons,List.length_nil]
  refine ⟨?_,trivial,?_,by simp [outer,ne]⟩
  · rw [List.take_add, List.take_left, List.drop_left]
    rfl
  · rw [List.drop_left]

theorem Spliced.covers_all {P : Pegs p}
    (sp : Spliced r d c0 xs ys zs V)
    (other : ∀ Z, P Z → ¬ Avoids Z V) :
    ∀ Z, P Z → ¬ Avoids Z (word c0 (outer r xs ++ zs)) := by
  intro Z z avoid
  apply other Z z
  rw [← sp.inner]
  rw [word_append] at avoid
  exact avoid.parts.2.sub (high_sub ..)

theorem Spliced.fix_end (sp : Spliced r d c0 xs ys zs V)
    (home : ∀ i : Fin n, i.val < r → run c0 (outer r xs ++ zs) i = Y) :
    ∀ i : Fin n, i.val < r → run d (xs ++ ys) i = Y := by
  intro i hi
  rw [← sp.endpoints i hi]
  exact home i hi

theorem Spliced.idle (sp : Spliced r d c0 xs ys zs V)
    (off : ∀ i : Fin n, i.val < r → ¬ Visits zs i) :
    ∀ i : Fin n, i.val < r → ¬ Visits ys i := by
  intro i hi h
  apply off i hi
  rw [← visits_outer hi,sp.low,visits_outer hi]
  exact h


open Propagation FirstSplit

/-- The price certificate is precisely the reverse bound to the tower
clip inequality. Equality in the half length makes the play shortest
among all endpoints, with no assumptions on its orientation. -/
theorem cheapest {i : Nat} {w : Word (i+3)} {V : Word (i+3)}
    {pr : Nat} (h : Active i n (fun _ => True) w pr V)
    (large : i+2 ≤ n) (price : distance i n + 1 = 2 * w.length)
    {b : Board n (i+3)} {ms : List (Move n (i+3))} (real : word b ms = V) :
    ∀ (a : Board n (i+3)) (ys : List (Move n (i+3))),
      LegalPath a ys → (∀ j, Visits ys j) → ms.length ≤ ys.length := by
  intro a us leg all
  obtain ⟨f, cost, _, bound⟩ := grosu_exact (i+3) n (by omega)
  rw [ite_eq_right (by omega : ¬ n < i+3-1)] at cost
  have lo := bound a us leg all
  have hi := h.price
  rw [← real,length_word] at hi
  rw [frameStewart_distance] at hi price
  omega

theorem asStage (sp : Spliced r d c0 xs ys zs V)
    (live : GrosuCut.Covers r (xs ++ ys))
    (initial : ∀ i : Fin n, i.val < r → d i ≠ Y)
    (avoids : Avoids Y V) (used : ∀ Z, Others Y Z → ¬ Avoids Z V)
    (least : ∀ (b : Board n p) (us : List (Move n p)),
      LegalPath b us → (∀ i, Visits us i) → (outer r xs ++ zs).length ≤ us.length) :
    Parity.Stage r Y c0 [] (outer r xs) zs := by
  refine ⟨sp.legal, sp.active live, least, ?_, fun _ h => low_steps h, ?_, ?_⟩
  · intro i h
    rw [sp.agree i h]
    exact initial i h
  · rw [run,sp.inner]
    exact avoids
  · intro x h
    rw [run,sp.inner]
    exact used x h

/-- The number of inner letters preserved is fixed, so the equality
of the price of the first group transfers the sharp bound one level up. -/
theorem price_up {i n : Nat} {p : Nat} {V W : Word p} {P : Pegs p} {u t a : Nat}
    {ms : List (Move n p)} {b : Board n p} {l : Nat}
    (v : Active i (n-u) P W a V)
    (head : distance (i+1) u = 2*l+1)
    (parts : distance (i+1) n = 2 * distance (i+1) u + distance i (n-u))
    (len : ms.length + W.length + l = t + V.length) :
    4 * (word b ms).length + distance (i+1) n ≤ 4*t + (2*(i+1)+3) := by
  rw [length_word]
  have paid := v.price
  omega

end Hanoi.Replay.Bridge
