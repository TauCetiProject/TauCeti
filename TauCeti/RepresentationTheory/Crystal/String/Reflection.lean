/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Basic

/-!
# Reversing a simple-root crystal string

In a normal crystal, the involution reversing an `i`-string exchanges the raising and lowering
lengths and reflects the weight by the simple reflection. It gives a bijection between the
weight fibres at `μ` and `sᵢ μ`, without finiteness of the crystal or of the root system.

The *dot string reflection* (`TauCeti.NormalCrystal.dotStringReflection`) reverses the string and
then lowers once. It is an involution, and on the elements with `εᵢ ≠ 0` it moves the weight
`μ` to `sᵢ μ - αᵢ`.

Only rank-one normality is used here. In particular, this file does not assert that these
involutions satisfy the braid relations on an arbitrary normal crystal. Their weight-fibre
bijections suffice to prove reflection invariance of finite crystal characters.

## References

* D. Bump and A. Schilling, *Crystal bases: representations and combinatorics*,
  World Scientific (2017), Ch. 2 (strings and crystal reflections).
-/

public section

namespace TauCeti.NormalCrystal

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystal P b B)
  (i : b.support)

/-- Reverse the simple-root string through `x`: lower `φ - ε` times in its upper half,
or raise `ε - φ` times in its lower half. -/
noncomputable def stringReflection (x : B) : B :=
  if c.ε i x ≤ c.φ i x then
    (c.fIter i (c.φ i x - c.ε i x) x).get (c.isSome_fIter_iff.mpr (Nat.sub_le _ _))
  else
    (c.eIter i (c.ε i x - c.φ i x) x).get (c.isSome_eIter_iff.mpr (Nat.sub_le _ _))

/-- In the upper half of a string, reversal is iterated lowering. -/
theorem fIter_eq_some_stringReflection {x : B} (h : c.ε i x ≤ c.φ i x) :
    c.fIter i (c.φ i x - c.ε i x) x = some (c.stringReflection i x) := by
  unfold stringReflection
  rw [ite_eq_left h]
  exact (Option.some_get _).symm

/-- In the lower half of a string, reversal is iterated raising. Equality belongs to both
halves, since reversal then fixes the middle of the string. -/
theorem eIter_eq_some_stringReflection {x : B} (h : c.φ i x ≤ c.ε i x) :
    c.eIter i (c.ε i x - c.φ i x) x = some (c.stringReflection i x) := by
  by_cases h' : c.ε i x ≤ c.φ i x
  · have heq := le_antisymm h' h
    have hf := c.fIter_eq_some_stringReflection i h'
    simpa [heq] using hf
  · unfold stringReflection
    rw [ite_eq_right h']
    exact (Option.some_get _).symm

/-- String reversal exchanges raising and lowering lengths. -/
@[simp]
theorem ε_stringReflection (x : B) : c.ε i (c.stringReflection i x) = c.φ i x := by
  by_cases h : c.ε i x ≤ c.φ i x
  · have := c.ε_of_fIter_eq_some (c.fIter_eq_some_stringReflection i h)
    omega
  · have := c.ε_of_eIter_eq_some
      (c.eIter_eq_some_stringReflection i (le_of_not_ge h))
    omega

/-- String reversal exchanges lowering and raising lengths. -/
@[simp]
theorem φ_stringReflection (x : B) : c.φ i (c.stringReflection i x) = c.ε i x := by
  by_cases h : c.ε i x ≤ c.φ i x
  · have := c.φ_of_fIter_eq_some (c.fIter_eq_some_stringReflection i h)
    omega
  · have := c.φ_of_eIter_eq_some
      (c.eIter_eq_some_stringReflection i (le_of_not_ge h))
    omega

/-- Reversing a string twice is the identity. -/
@[simp]
theorem stringReflection_stringReflection (x : B) :
    c.stringReflection i (c.stringReflection i x) = x := by
  by_cases h : c.ε i x ≤ c.φ i x
  · have hback := c.eIter_eq_some_stringReflection i
      (x := c.stringReflection i x) (by simpa using h)
    simp only [ε_stringReflection, φ_stringReflection] at hback
    exact Option.some.inj (hback.symm.trans
      (c.fIter_eq_some_iff.mp (c.fIter_eq_some_stringReflection i h)))
  · have hback := c.fIter_eq_some_stringReflection i
      (x := c.stringReflection i x) (by simpa using le_of_not_ge h)
    simp only [ε_stringReflection, φ_stringReflection] at hback
    exact Option.some.inj (hback.symm.trans
      (c.fIter_eq_some_iff.mpr (c.eIter_eq_some_stringReflection i (le_of_not_ge h))))

/-- The involutive permutation reversing every `i`-string. This is not a strict crystal
isomorphism: it reflects, rather than preserves, weights. -/
noncomputable def stringReflectionEquiv : B ≃ B :=
  Function.Involutive.toPerm (c.stringReflection i) (c.stringReflection_stringReflection i)

@[simp]
theorem stringReflectionEquiv_apply (x : B) :
    c.stringReflectionEquiv i x = c.stringReflection i x := (rfl)

@[simp]
theorem stringReflectionEquiv_symm :
    (c.stringReflectionEquiv i).symm = c.stringReflectionEquiv i := (rfl)

/-- Reversing an `i`-string acts on weights by the actual simple-root reflection. -/
@[simp]
theorem wt_stringReflection (x : B) :
    c.wt (c.stringReflection i x) = P.reflection i (c.wt x) := by
  have hpair := c.φ_sub_ε i x
  simp only [P.reflection_apply, LinearMap.flip_apply, ← hpair]
  by_cases h : c.ε i x ≤ c.φ i x
  · rw [c.wt_of_fIter_eq_some (c.fIter_eq_some_stringReflection i h)]
    push_cast [Nat.cast_sub h, ← Nat.cast_smul_eq_nsmul ℤ]
    module
  · rw [c.wt_of_eIter_eq_some (c.eIter_eq_some_stringReflection i (le_of_not_ge h))]
    push_cast [Nat.cast_sub (le_of_not_ge h), ← Nat.cast_smul_eq_nsmul ℤ]
    module

/-- String reversal fixes an element exactly when its weight lies on the simple wall. -/
@[simp]
theorem stringReflection_eq_self_iff (x : B) :
    c.stringReflection i x = x ↔ P.toLinearMap (c.wt x) (P.coroot i) = 0 := by
  have hlen := c.φ_sub_ε i x
  constructor
  · intro h
    have hswap := c.ε_stringReflection i x
    rw [h] at hswap
    omega
  · intro h
    have heq : c.ε i x = c.φ i x := by omega
    have hf := c.fIter_eq_some_stringReflection i heq.le
    simpa [heq] using hf.symm

/-- String reversal identifies the weight fibres at `μ` and `sᵢ μ`. -/
noncomputable def weightFiberReflectionEquiv (μ : X) :
    {x : B // c.wt x = μ} ≃ {x : B // c.wt x = P.reflection i μ} :=
  (c.stringReflectionEquiv i).subtypeEquiv fun x => by
    simp [(P.reflection i).injective.eq_iff]

@[simp]
theorem weightFiberReflectionEquiv_apply (μ : X) (x : {x : B // c.wt x = μ}) :
    (c.weightFiberReflectionEquiv i μ x).val = c.stringReflection i x := (rfl)

/-- Reflection preserves weight multiplicities. `Nat.card` also makes sense without a
finiteness assumption, although finite fibres are the usual application. -/
@[simp]
theorem card_weightFiber_reflection (μ : X) :
    Nat.card {x : B // c.wt x = P.reflection i μ} = Nat.card {x : B // c.wt x = μ} :=
  (Nat.card_congr (c.weightFiberReflectionEquiv i μ)).symm

/-! ### The dot string reflection -/

/-- The **dot string reflection** of `x` along the simple root `αᵢ`: the element of the `i`-string
of `x` whose raising length is `φᵢ(x) + 1`, obtained by reversing the string
(`TauCeti.NormalCrystal.stringReflection`) and lowering once. It is defined when `εᵢ(x) ≠ 0`;
otherwise it returns `x` (`TauCeti.NormalCrystal.dotStringReflection_of_ε_eq_zero`). -/
noncomputable def dotStringReflection (x : B) : B :=
  (c.f i (c.stringReflection i x)).getD x

variable {c i} {x : B}

/-- The dot string reflection is one lowering after the string reversal. -/
theorem f_stringReflection_eq_some_dotStringReflection (hx : c.ε i x ≠ 0) :
    c.f i (c.stringReflection i x) = some (c.dotStringReflection i x) := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp
    (c.f_ne_none_iff.mpr (by rwa [φ_stringReflection]))
  rw [dotStringReflection, hy, Option.getD_some]

/-- The dot string reflection fixes the elements with `εᵢ = 0`. -/
@[simp]
theorem dotStringReflection_of_ε_eq_zero (hx : c.ε i x = 0) : c.dotStringReflection i x = x := by
  have hf : c.f i (c.stringReflection i x) = none := by
    by_contra h
    exact c.f_ne_none_iff.mp h (by rw [φ_stringReflection, hx])
  rw [dotStringReflection, hf, Option.getD_none]

/-- The dot string reflection has raising length `φᵢ(x) + 1`. -/
theorem ε_dotStringReflection (hx : c.ε i x ≠ 0) :
    c.ε i (c.dotStringReflection i x) = c.φ i x + 1 := by
  rw [c.ε_of_f_eq_some (f_stringReflection_eq_some_dotStringReflection hx), ε_stringReflection]

/-- The dot string reflection has lowering length `εᵢ(x) - 1`. -/
theorem φ_dotStringReflection_add_one (hx : c.ε i x ≠ 0) :
    c.φ i (c.dotStringReflection i x) + 1 = c.ε i x := by
  rw [c.φ_of_f_eq_some (f_stringReflection_eq_some_dotStringReflection hx), φ_stringReflection]

/-- **The dot string reflection moves the weight by the dot action** `sᵢ ⬝ μ = sᵢ μ - αᵢ`. -/
theorem wt_dotStringReflection (hx : c.ε i x ≠ 0) :
    c.wt (c.dotStringReflection i x) = P.reflection i (c.wt x) - P.root i := by
  rw [c.wt_of_f_eq_some (f_stringReflection_eq_some_dotStringReflection hx), wt_stringReflection]

/-- The dot string reflection is defined as raising from `x` when `φᵢ(x) + 1 ≤ εᵢ(x)`. -/
theorem eIter_eq_some_dotStringReflection (h : c.φ i x + 1 ≤ c.ε i x) :
    c.eIter i (c.ε i x - (c.φ i x + 1)) x = some (c.dotStringReflection i x) := by
  have hr := c.eIter_eq_some_stringReflection i (x := x) (by omega)
  rw [show c.ε i x - c.φ i x = c.ε i x - (c.φ i x + 1) + 1 by omega, c.eIter_succ'] at hr
  obtain ⟨y, hy, he⟩ := Option.bind_eq_some_iff.mp hr
  rw [hy, ← Option.some_inj.mp ((c.e_eq_some_iff.mp he).symm.trans
    (f_stringReflection_eq_some_dotStringReflection (by omega)))]

/-- The dot string reflection is defined as lowering from `x` when `εᵢ(x) ≤ φᵢ(x) + 1`. -/
theorem fIter_eq_some_dotStringReflection (hx : c.ε i x ≠ 0) (h : c.ε i x ≤ c.φ i x + 1) :
    c.fIter i (c.φ i x + 1 - c.ε i x) x = some (c.dotStringReflection i x) := by
  rcases h.lt_or_eq with h | h
  · rw [show c.φ i x + 1 - c.ε i x = c.φ i x - c.ε i x + 1 by omega, c.fIter_succ',
      c.fIter_eq_some_stringReflection i (by omega), Option.bind_some,
      f_stringReflection_eq_some_dotStringReflection hx]
  · have he := c.eIter_eq_some_stringReflection i (x := x) (by omega)
    rw [show c.ε i x - c.φ i x = 1 by omega, c.eIter_one, c.e_eq_some_iff,
      f_stringReflection_eq_some_dotStringReflection hx] at he
    rw [h, Nat.sub_self, c.fIter_zero, he]

/-- **The dot string reflection is an involution.** -/
@[simp]
theorem dotStringReflection_dotStringReflection (x : B) :
    c.dotStringReflection i (c.dotStringReflection i x) = x := by
  by_cases hx : c.ε i x = 0
  · rw [dotStringReflection_of_ε_eq_zero hx, dotStringReflection_of_ε_eq_zero hx]
  have hε := ε_dotStringReflection hx
  have hφ := φ_dotStringReflection_add_one hx
  have hy : c.ε i (c.dotStringReflection i x) ≠ 0 := by omega
  by_cases h : c.ε i x ≤ c.φ i x + 1
  · have he := eIter_eq_some_dotStringReflection (c := c) (i := i)
      (x := c.dotStringReflection i x) (by omega)
    rw [show c.ε i (c.dotStringReflection i x) - (c.φ i (c.dotStringReflection i x) + 1) =
      c.φ i x + 1 - c.ε i x by omega] at he
    exact Option.some_inj.mp
      (he.symm.trans (c.fIter_eq_some_iff.mp (fIter_eq_some_dotStringReflection hx h)))
  · have hf := fIter_eq_some_dotStringReflection hy (by omega)
    rw [show c.φ i (c.dotStringReflection i x) + 1 - c.ε i (c.dotStringReflection i x) =
      c.ε i x - (c.φ i x + 1) by omega] at hf
    exact Option.some_inj.mp (hf.symm.trans
      (c.fIter_eq_some_iff.mpr (eIter_eq_some_dotStringReflection (by omega))))

end TauCeti.NormalCrystal
