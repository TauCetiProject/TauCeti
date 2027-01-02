/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Basic
public import TauCeti.Algebra.BigOperators.Finprod

/-!
# Linear maps of completed combinations given by supported kernels

Let `F₁ : S₁ → ℝ` and `F₀ : S₀ → ℝ` be potentials, and let `m : S₁ → S₀ → R` be a *kernel*:
`m p₁ p₀` is the coefficient of the output generator `p₀` in the image of the input generator
`p₁`. Suppose that

* `m p₁ p₀ ≠ 0` implies `F₀ p₀ ≤ F₁ p₁ + C` for a fixed constant `C`, and
* each output function `m p₁` is itself a completed combination.

Then for a completed combination `a` the sum `∑ a(p₁) m(p₁, p₀)` has finitely many nonzero terms,
and it defines a linear map `NovikovModule R F₁ → NovikovModule R F₀`
(`NovikovModule.kernelMap`), which shifts potential cutoffs by `C`.

Floer and Novikov differentials, continuation maps, chain homotopies and comparison maps are all
of this form: the generators are lifted critical points or capped orbits, the potentials are the
action functionals, `m` counts rigid trajectories, and the potential bound is the energy estimate.
The kernel of a composite is the matrix product `∑ m(p₁, p₀) m'(p₀, p₂)` of the two kernels
(`NovikovModule.kernelComp`). It is again supported, with the sum of the two constants, and the
composite of the two linear maps is the linear map of the composite kernel
(`NovikovModule.kernelMap_kernelMap`). Hence identities between chain maps, such as `d ∘ d = 0`
or `f ∘ g - id = d ∘ h + h ∘ d`, follow from the corresponding identities between kernels.

Suppose next that each `Sₗ` is a finite disjoint union of torsors under a group `H` with
equivariant potentials, and that the kernel is unchanged when the input and the output are
translated by the same element. In lift coordinates the map is given by the matrix of Novikov
series of the kernel in the reference generators (`NovikovModule.coordinates_kernelMap`), so it is
linear over the Novikov ring (`NovikovModule.novikovKernelMap`). No discreteness or injectivity of
the periods is assumed.

## Main definitions

* `TauCeti.NovikovModule.kernelMap`: the linear map given by a supported kernel.
* `TauCeti.NovikovModule.kernelComp`: the composite of two kernels.
* `TauCeti.NovikovModule.toKernel`: the matrix coefficients of a linear map.
* `TauCeti.NovikovModule.novikovKernelMap`: the map of an invariant kernel, as a linear map over
  the Novikov ring.

## Main results

* `TauCeti.NovikovModule.kernelMap_apply_val_eq_zero`: the map shifts potential cutoffs by the
  constant of the potential bound.
* `TauCeti.NovikovModule.potential_le_of_kernelComp_ne_zero`,
  `TauCeti.NovikovModule.kernelComp_mem`: the composite kernel is supported.
* `TauCeti.NovikovModule.finite_support_kernelComp`: a composite of kernels with finite outputs
  has finite outputs.
* `TauCeti.NovikovModule.kernelComp_assoc`: composing kernels with finite outputs is associative.
* `TauCeti.NovikovModule.kernelMap_kernelMap`: composition of maps is composition of kernels.
* `TauCeti.NovikovModule.kernelMap_comp_eq_kernelMap_comp_iff`: two composites of maps are equal
  exactly when the composite kernels are.
* `TauCeti.NovikovModule.kernelMap_add`, `TauCeti.NovikovModule.kernelMap_zero`: the map is
  additive in the kernel.
* `TauCeti.NovikovModule.kernelMap_sub_kernelMap`: a kernel homotopy between two kernels gives a
  chain homotopy between their maps.
* `TauCeti.NovikovModule.kernelMap_eq_id`: the identity kernel gives the identity map, as the
  special case of a diagonal kernel (`TauCeti.NovikovModule.kernelMap_diagonal_apply_val`).
* `TauCeti.NovikovModule.finite_support_diagonal`: a diagonal kernel has finite outputs.
* `TauCeti.NovikovModule.kernelMap_inj`: a kernel map determines its kernel, through
  the images of point masses (`TauCeti.NovikovModule.kernelMap_single_apply_val`).
* `TauCeti.NovikovModule.coordinates_kernelMap`: the matrix formula in lift coordinates.
* `TauCeti.NovikovModule.coordinates_kernelMap_basis`: the coordinates of the image of a basis
  vector.

## References

* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
* A. Pajitnov, *Circle-valued Morse Theory*, de Gruyter 2006, Chapter 3.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*,
  IAS/Park City Math. Ser. 7 (1999), 143–229.
-/

public section

noncomputable section

open Function

namespace TauCeti

namespace NovikovModule

section Map

variable {R S₁ S₂ S₀ : Type*} [Semiring R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}

/-- Under a potential bound, only finitely many terms of a sum of kernel values weighted by a
completed combination are nonzero. -/
theorem finite_support_mul {S : Type*} {F : S → ℝ} {κ : S → R} {T : ℝ}
    (hκ : ∀ s, κ s ≠ 0 → T ≤ F s) (c : NovikovModule R F) :
    (support fun s => c.val s * κ s).Finite :=
  (finite_ge c T).subset fun s hs => ⟨left_ne_zero_of_mul hs, hκ s (right_ne_zero_of_mul hs)⟩

/-- Summing completed outputs of a kernel with a potential bound against a completed combination
gives a completed combination. -/
theorem finsum_mul_mem {S : Type*} {F : S → ℝ} {κ : S → S₀ → R} {D : ℝ}
    (hκ : ∀ s p₀, κ s p₀ ≠ 0 → F₀ p₀ ≤ F s + D) (hκfin : ∀ s, κ s ∈ NovikovModule R F₀)
    (c : NovikovModule R F) :
    (fun p₀ => ∑ᶠ s, c.val s * κ s p₀) ∈ NovikovModule R F₀ := by
  refine mem_iff.2 fun T => ((finite_ge c (T - D)).biUnion
    fun s _ => mem_iff.1 (hκfin s) T).subset ?_
  rintro p₀ ⟨hp, hT⟩
  obtain ⟨s, hs⟩ : ∃ s, c.val s * κ s p₀ ≠ 0 := by
    by_contra! h
    exact hp (finsum_eq_zero_of_forall_eq_zero h)
  have h₀ := hκ _ _ (right_ne_zero_of_mul hs)
  exact Set.mem_biUnion (x := s) ⟨left_ne_zero_of_mul hs, by linarith⟩
    ⟨right_ne_zero_of_mul hs, hT⟩

variable {C : ℝ} {m : S₁ → S₀ → R}
  (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
  (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀)

include hm in
/-- For a kernel obeying a potential bound, each coefficient of the image is a sum with finitely
many nonzero terms. -/
theorem finite_support_mul_kernelMap (a : NovikovModule R F₁) (p₀ : S₀) :
    (support fun p₁ => a.val p₁ * m p₁ p₀).Finite :=
  finite_support_mul (T := F₀ p₀ - C) (fun p₁ h => by linarith [hm p₁ p₀ h]) a

/-- The linear map of completed combinations given by a kernel `m` with potential bound `C` and
completed outputs: the coefficient of `p₀` in the image of `a` is the finite sum
`∑ a(p₁) m(p₁, p₀)` over all input generators. -/
def kernelMap : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀ where
  toFun a := ⟨_, finsum_mul_mem (D := C) hm hmfin a⟩
  map_add' a a' := Subtype.ext <| funext fun p₀ => by
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    exact finsum_add_distrib (finite_support_mul_kernelMap hm a p₀)
      (finite_support_mul_kernelMap hm a' p₀)
  map_smul' c a := Subtype.ext <| funext fun p₀ => by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_finsum' _ c (finite_support_mul_kernelMap hm a p₀)]
    exact finsum_congr fun p₁ => mul_assoc _ _ _

/-- The coefficient of a generator in an image is the sum, over all input generators, of the
product of their coefficients with the kernel. -/
@[simp]
theorem kernelMap_apply_val (a : NovikovModule R F₁) (p₀ : S₀) :
    (kernelMap hm hmfin a).val p₀ = ∑ᶠ p₁, a.val p₁ * m p₁ p₀ :=
  (rfl)

/-- A coefficient of an image is a sum over any finite set containing every support generator
with nonzero kernel coefficient. -/
theorem kernelMap_apply_val_eq_sum (a : NovikovModule R F₁) (p₀ : S₀) {s : Finset S₁}
    (hs : ∀ p₁, a.val p₁ ≠ 0 → m p₁ p₀ ≠ 0 → p₁ ∈ s) :
    (kernelMap hm hmfin a).val p₀ = ∑ p₁ ∈ s, a.val p₁ * m p₁ p₀ := by
  rw [kernelMap_apply_val]
  exact finsum_eq_sum_of_support_subset _ fun p₁ hp =>
    hs p₁ (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)

/-- A kernel map sends a generator to its row of the kernel. -/
@[simp]
theorem kernelMap_ofFinsupp_single_val (p₁ : S₁) :
    (kernelMap hm hmfin (ofFinsupp F₁ (Finsupp.single p₁ 1))).val = m p₁ := by
  classical
  ext p₀
  rw [kernelMap_apply_val, finsum_eq_single _ p₁ fun p hp => by
    simp [Ne.symm hp]]
  simp

/-- A kernel whose rows have finitely many nonzero entries maps finite combinations to finite
combinations. -/
theorem kernelMap_ofFinsupp_mem_range (hm' : ∀ p₁, (support (m p₁)).Finite) (a : S₁ →₀ R) :
    kernelMap hm hmfin (ofFinsupp F₁ a) ∈ LinearMap.range (ofFinsupp F₀) := by
  refine mem_range_ofFinsupp_iff.2 ((a.hasFiniteSupport.biUnion fun p₁ _ => hm' p₁).subset ?_)
  intro p₀ hp₀
  obtain ⟨p₁, hp⟩ : ∃ p₁, a p₁ * m p₁ p₀ ≠ 0 := by
    by_contra! h
    exact hp₀ (by simp [h])
  exact Set.mem_biUnion (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)

/-- The map shifts potential cutoffs by the constant of the potential bound: if `a` vanishes
above `D`, then its image vanishes above `D + C`. -/
theorem kernelMap_apply_val_eq_zero {a : NovikovModule R F₁} {D : ℝ}
    (ha : ∀ s, D < F₁ s → a.val s = 0) {p₀ : S₀} (hp : D + C < F₀ p₀) :
    (kernelMap hm hmfin a).val p₀ = 0 := by
  rw [kernelMap_apply_val]
  refine finsum_eq_zero_of_forall_eq_zero fun p₁ => ?_
  by_contra hp₁
  have h₁ : F₁ p₁ ≤ D := not_lt.1 fun h => left_ne_zero_of_mul hp₁ (ha _ h)
  have h₀ := hm _ _ (right_ne_zero_of_mul hp₁)
  linarith

/-- The map of a sum of kernels is the sum of their maps. The three potential bounds may have
different constants. -/
theorem kernelMap_add {C' C'' : ℝ} {m' : S₁ → S₀ → R}
    (hm' : ∀ p₁ p₀, m' p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C') (hmfin' : ∀ p₁, m' p₁ ∈ NovikovModule R F₀)
    (hmm' : ∀ p₁ p₀, (m + m') p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C'')
    (hmmfin' : ∀ p₁, (m + m') p₁ ∈ NovikovModule R F₀) :
    kernelMap hmm' hmmfin' = kernelMap hm hmfin + kernelMap hm' hmfin' := by
  ext a p₀
  simp only [kernelMap_apply_val, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, mul_add]
  exact finsum_add_distrib (finite_support_mul_kernelMap hm a p₀)
    (finite_support_mul_kernelMap hm' a p₀)

/-- The zero kernel gives the zero map. -/
@[simp]
theorem kernelMap_zero (hm : ∀ p₁ p₀, (0 : S₁ → S₀ → R) p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
    (hmfin : ∀ p₁, (0 : S₁ → S₀ → R) p₁ ∈ NovikovModule R F₀) :
    kernelMap hm hmfin = 0 := by
  ext a p₀
  simp

/-- A diagonal kernel, with coefficient `s p` from `p` to itself and `0` off the diagonal,
satisfies the potential bound with constant `0`. -/
theorem potential_le_of_diagonal_ne_zero {S : Type*} [DecidableEq S] {F : S → ℝ} {s : S → R}
    {p q : S} (h : (if p = q then s p else 0) ≠ 0) : F q ≤ F p + 0 := by
  by_cases hpq : p = q
  · simp [hpq]
  · simp [hpq] at h

/-- A diagonal kernel, with coefficient `s p` from `p` to itself and `0` off the diagonal, has
finite outputs. -/
theorem finite_support_diagonal {M S : Type*} [Zero M] [DecidableEq S] (s : S → M) (p : S) :
    (support fun q => if p = q then s p else 0).Finite :=
  (Set.finite_singleton p).subset fun q hq => by
    by_contra h
    have hpq : ¬p = q := fun e => h e.symm
    simp [hpq] at hq

/-- A diagonal kernel has completed outputs. -/
theorem diagonal_mem {S : Type*} [DecidableEq S] {F : S → ℝ} (s : S → R) (p : S) :
    (fun q => if p = q then s p else 0) ∈ NovikovModule R F :=
  mem_of_finite_support (finite_support_diagonal s p)

/-- A diagonal kernel, with coefficient `s p` from `p` to itself and `0` off the diagonal,
multiplies each coefficient by `s`. -/
theorem kernelMap_diagonal_apply_val {S : Type*} [DecidableEq S] {F : S → ℝ} {s : S → R}
    (hm : ∀ p q, (if p = q then s p else 0) ≠ 0 → F q ≤ F p + C)
    (hmfin : ∀ p, (fun q => if p = q then s p else 0) ∈ NovikovModule R F)
    (a : NovikovModule R F) (q : S) :
    (kernelMap hm hmfin a).val q = a.val q * s q := by
  rw [kernelMap_apply_val, finsum_eq_single _ q fun p hp => by simp [hp]]
  simp

/-- The identity kernel, with coefficient `1` on the diagonal and `0` off it, gives the identity
map. -/
@[simp]
theorem kernelMap_eq_id {S : Type*} [DecidableEq S] {F : S → ℝ}
    (hm : ∀ p q, (if p = q then (1 : R) else 0) ≠ 0 → F q ≤ F p + C)
    (hmfin : ∀ p, (fun q => if p = q then (1 : R) else 0) ∈ NovikovModule R F) :
    kernelMap hm hmfin = LinearMap.id := by
  ext a q
  simpa using kernelMap_diagonal_apply_val (s := fun _ => 1) hm hmfin a q

/-- The image of the point mass `r` at an input generator `p₁` has the coefficients `r * m p₁`
of the output of the kernel at `p₁`. -/
@[simp high]
theorem kernelMap_single_apply_val [DecidableEq S₁] (p₁ : S₁) (r : R) (p₀ : S₀) :
    (kernelMap hm hmfin (single p₁ r)).val p₀ = r * m p₁ p₀ := by
  rw [kernelMap_apply_val, finsum_eq_single _ p₁ fun p hp => by simp [hp]]
  simp

/-- **A kernel map determines its kernel.** Two kernel maps, possibly with different potential
bounds, coincide exactly when their kernels do. -/
@[simp]
theorem kernelMap_inj {C' : ℝ} {m' : S₁ → S₀ → R}
    (hm' : ∀ p₁ p₀, m' p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C')
    (hmfin' : ∀ p₁, m' p₁ ∈ NovikovModule R F₀) :
    kernelMap hm hmfin = kernelMap hm' hmfin' ↔ m = m' := by
  classical
  refine ⟨fun h => funext fun p₁ => funext fun p₀ => ?_, ?_⟩
  · simpa only [kernelMap_single_apply_val, one_mul] using
      congrArg (fun f => (f (single p₁ 1)).val p₀) h
  · rintro rfl
    ext a p₀
    simp

end Map

section Kernel

variable {R S₁ S₀ : Type*} [Semiring R] {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ}

/-- The kernel of a linear map of completed combinations: the coefficient of the output
generator `p₀` in the image of the input generator `p₁`. -/
def toKernel (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (p₁ : S₁) (p₀ : S₀) : R :=
  (f (ofFinsupp F₁ (Finsupp.single p₁ 1))).val p₀

variable {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀}

@[simp]
theorem toKernel_apply (p₁ : S₁) (p₀ : S₀) :
    toKernel f p₁ p₀ = (f (ofFinsupp F₁ (Finsupp.single p₁ 1))).val p₀ :=
  (rfl)

/-- Each row of the kernel of a linear map is a completed combination. -/
theorem toKernel_mem (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (p₁ : S₁) :
    toKernel f p₁ ∈ NovikovModule R F₀ :=
  (f _).property

/-- The kernel of a kernel map is its kernel. -/
@[simp]
theorem toKernel_kernelMap {C : ℝ} {m : S₁ → S₀ → R}
    (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
    (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀) : toKernel (kernelMap hm hmfin) = m := by
  ext p₁ p₀
  rw [toKernel_apply, kernelMap_ofFinsupp_single_val]

end Kernel

section Comp

variable {R S₁ S₂ S₀ : Type*} [Semiring R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}

/-- The composite of a kernel `m` from `S₁` to `S₀` with a kernel `m'` from `S₀` to `S₂`: the
matrix product `∑ m(p₁, p₀) m'(p₀, p₂)` over the intermediate generators. -/
def kernelComp (m : S₁ → S₀ → R) (m' : S₀ → S₂ → R) (p₁ : S₁) (p₂ : S₂) : R :=
  ∑ᶠ p₀, m p₁ p₀ * m' p₀ p₂

/-- A coefficient of a composite kernel is the sum over intermediate generators. -/
theorem kernelComp_apply (m : S₁ → S₀ → R) (m' : S₀ → S₂ → R) (p₁ : S₁) (p₂ : S₂) :
    kernelComp m m' p₁ p₂ = ∑ᶠ p₀, m p₁ p₀ * m' p₀ p₂ :=
  (rfl)

/-- Multiplying the first kernel by a scalar that depends only on its input generator, and is
left-regular there, multiplies the coefficient of the composite at that generator by the same
scalar. -/
theorem kernelComp_mul_left {c : S₁ → R} (m : S₁ → S₀ → R) (m' : S₀ → S₂ → R) {p₁ : S₁}
    (hc : IsLeftRegular (c p₁)) (p₂ : S₂) :
    kernelComp (fun p p₀ ↦ c p * m p p₀) m' p₁ p₂ = c p₁ * kernelComp m m' p₁ p₂ := by
  simp only [kernelComp_apply, hc.mul_finsum, mul_assoc]

/-- Composing with the zero kernel gives the zero kernel. -/
@[simp]
theorem kernelComp_zero (m : S₁ → S₀ → R) : kernelComp m (0 : S₀ → S₂ → R) = 0 := by
  ext p₁ p₂
  simp [kernelComp_apply]

/-- Composing the zero kernel with a kernel gives the zero kernel. -/
@[simp]
theorem zero_kernelComp (m' : S₀ → S₂ → R) : kernelComp (0 : S₁ → S₀ → R) m' = 0 := by
  ext p₁ p₂
  simp [kernelComp_apply]

/-- Composing with the identity kernel `if p = q then 1 else 0` on the output generators does not
change a kernel. -/
@[simp]
theorem kernelComp_ite_eq [DecidableEq S₀] (m : S₁ → S₀ → R) :
    kernelComp m (fun p q : S₀ ↦ if p = q then 1 else 0) = m := by
  ext p₁ p₀
  rw [kernelComp_apply, finsum_eq_single _ p₀ fun q hq ↦ by simp [hq]]
  simp

/-- Composing with the identity kernel `if p = q then 1 else 0` on the input generators does not
change a kernel. -/
@[simp]
theorem ite_eq_kernelComp [DecidableEq S₀] (m : S₀ → S₂ → R) :
    kernelComp (fun p q : S₀ ↦ if p = q then 1 else 0) m = m := by
  ext p₀ p₂
  rw [kernelComp_apply, finsum_eq_single _ p₀ fun q hq ↦ by simp [Ne.symm hq]]
  simp

variable {C C' : ℝ} {m : S₁ → S₀ → R} {m' : S₀ → S₂ → R}

/-- **Potential bound of a composite kernel.** If the outputs of `m` at `p₁` have potential at
most `D` and `m'` raises potentials by at most `C'`, then the outputs of the composite kernel at
`p₁` have potential at most `D + C'`. -/
theorem potential_le_of_kernelComp_ne_zero {D : ℝ} {p₁ : S₁} {p₂ : S₂}
    (hm : ∀ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ D) (hm' : ∀ p₀, m' p₀ p₂ ≠ 0 → F₂ p₂ ≤ F₀ p₀ + C')
    (h : kernelComp m m' p₁ p₂ ≠ 0) : F₂ p₂ ≤ D + C' := by
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, m p₁ p₀ * m' p₀ p₂ ≠ 0 := exists_ne_zero_of_finsum_ne_zero h
  linarith [hm p₀ (left_ne_zero_of_mul hp₀), hm' p₀ (right_ne_zero_of_mul hp₀)]

/-- **Degree of a composite kernel.** If the outputs of `m` at `p₁` have degree `d₁ p₁ + a` and
`m'` raises degrees by `b`, then the outputs of the composite kernel at `p₁` have degree
`d₁ p₁ + a + b`. -/
theorem degree_eq_of_kernelComp_ne_zero {d₁ : S₁ → ℤ} {d₀ : S₀ → ℤ} {d₂ : S₂ → ℤ} {a b : ℤ}
    {p₁ : S₁} {p₂ : S₂} (hm : ∀ p₀, m p₁ p₀ ≠ 0 → d₀ p₀ = d₁ p₁ + a)
    (hm' : ∀ p₀, m' p₀ p₂ ≠ 0 → d₂ p₂ = d₀ p₀ + b) (h : kernelComp m m' p₁ p₂ ≠ 0) :
    d₂ p₂ = d₁ p₁ + a + b := by
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, m p₁ p₀ * m' p₀ p₂ ≠ 0 := exists_ne_zero_of_finsum_ne_zero h
  rw [hm' p₀ (right_ne_zero_of_mul hp₀), hm p₀ (left_ne_zero_of_mul hp₀)]

/-- **A factor common to all terms of a composite kernel.** If every term `m(p₁, p₀) m'(p₀, p₂)`
of the composite is `c` times the corresponding term of the composite of `l` and `l'`, for a
left-regular `c` (for instance a sign), then the composite of `m` and `m'` at `(p₁, p₂)` is `c`
times that of `l` and `l'`. No finiteness of the sums is needed. -/
theorem kernelComp_eq_mul_kernelComp {c : R} (hc : IsLeftRegular c) {l : S₁ → S₀ → R}
    {l' : S₀ → S₂ → R} {p₁ : S₁} {p₂ : S₂}
    (h : ∀ p₀, m p₁ p₀ * m' p₀ p₂ = c * (l p₁ p₀ * l' p₀ p₂)) :
    kernelComp m m' p₁ p₂ = c * kernelComp l l' p₁ p₂ := by
  rw [kernelComp_apply, kernelComp_apply, hc.mul_finsum]
  exact finsum_congr h

/-- **Finite outputs of a composite kernel.** If the output of `m` at `p₁` and every output of
`m'` are finite combinations, so is the output of the composite kernel at `p₁`. -/
theorem finite_support_kernelComp {p₁ : S₁} (hm : (support (m p₁)).Finite)
    (hm' : ∀ p₀, (support (m' p₀)).Finite) : (support (kernelComp m m' p₁)).Finite :=
  (hm.biUnion fun p₀ _ => hm' p₀).subset fun p₂ h => by
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, m p₁ p₀ * m' p₀ p₂ ≠ 0 := exists_ne_zero_of_finsum_ne_zero h
    exact Set.mem_biUnion (left_ne_zero_of_mul hp₀) (right_ne_zero_of_mul hp₀)

/-- **Associativity of composite kernels.** Composing kernels is associative when the rows of the
first two kernels are finite combinations; the third kernel is arbitrary. -/
theorem kernelComp_assoc {S₃ : Type*} {m' : S₀ → S₂ → R} (m'' : S₂ → S₃ → R)
    (hm : ∀ p, (support (m p)).Finite) (hm' : ∀ p, (support (m' p)).Finite) :
    kernelComp (kernelComp m m') m'' = kernelComp m (kernelComp m' m'') := by
  ext p r
  have hF {g : S₀ → R} (hg : ∀ s, g s ≠ 0 → m p s ≠ 0) : support g ⊆ (hm p).toFinset :=
    fun s hs ↦ (hm p).mem_toFinset.2 (hg s hs)
  simp only [kernelComp_apply]
  rw [finsum_eq_sum_of_support_subset _ (hF fun s ↦ left_ne_zero_of_mul),
    finsum_congr fun q ↦ by rw [finsum_mul' _ _ ((hm p).subset fun s ↦ left_ne_zero_of_mul),
      finsum_eq_sum_of_support_subset _ (hF fun s ↦ left_ne_zero_of_mul ∘ left_ne_zero_of_mul)],
    finsum_sum_comm _ (fun q s ↦ m p s * m' s q * m'' q r) fun s _ ↦
      (hm' s).subset fun q ↦ right_ne_zero_of_mul ∘ left_ne_zero_of_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_finsum' _ _ ((hm' s).subset fun q ↦ left_ne_zero_of_mul)]
  simp only [mul_assoc]

/-- **Completed outputs of a composite kernel.** If the output of `m` at `p₁` is a completed
combination and `m'` is supported, then the output of the composite kernel at `p₁` is a completed
combination. -/
theorem kernelComp_mem (hm' : ∀ p₀ p₂, m' p₀ p₂ ≠ 0 → F₂ p₂ ≤ F₀ p₀ + C')
    (hmfin' : ∀ p₀, m' p₀ ∈ NovikovModule R F₂) {p₁ : S₁} (hmfin : m p₁ ∈ NovikovModule R F₀) :
    kernelComp m m' p₁ ∈ NovikovModule R F₂ :=
  finsum_mul_mem hm' hmfin' ⟨m p₁, hmfin⟩

variable (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
  (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀)
  (hm' : ∀ p₀ p₂, m' p₀ p₂ ≠ 0 → F₂ p₂ ≤ F₀ p₀ + C')
  (hmfin' : ∀ p₀, m' p₀ ∈ NovikovModule R F₂)

include hm hmfin hm' in
/-- For a completed combination `a`, only finitely many pairs of an input generator and an
intermediate generator contribute to a coefficient of the image of `a` under a composite. -/
private theorem finite_support_mul_mul (a : NovikovModule R F₁) (p₂ : S₂) :
    (support fun x : S₀ × S₁ => a.val x.2 * m x.2 x.1 * m' x.1 p₂).Finite := by
  refine ((finite_ge a (F₂ p₂ - C' - C)).biUnion fun p₁ _ =>
    (finite_ge ⟨m p₁, hmfin p₁⟩ (F₂ p₂ - C')).image fun p₀ => (p₀, p₁)).subset ?_
  rintro ⟨p₀, p₁⟩ hx
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have h₁ := hm _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have h₂ := hm' _ _ (right_ne_zero_of_mul hx)
  exact Set.mem_biUnion (x := p₁) ⟨ha, by linarith⟩
    ⟨p₀, ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hx), by linarith⟩, rfl⟩

/-- **Composition of kernel maps.** Applying the maps of `m` and then of `m'` is the map of the
composite kernel. The potential bound of the composite may have any constant. -/
theorem kernelMap_kernelMap {C'' : ℝ}
    (hmm' : ∀ p₁ p₂, kernelComp m m' p₁ p₂ ≠ 0 → F₂ p₂ ≤ F₁ p₁ + C'')
    (hmmfin' : ∀ p₁, kernelComp m m' p₁ ∈ NovikovModule R F₂) (a : NovikovModule R F₁) :
    kernelMap hm' hmfin' (kernelMap hm hmfin a) = kernelMap hmm' hmmfin' a := by
  ext p₂
  simp only [kernelMap_apply_val, kernelComp_apply]
  calc
    ∑ᶠ p₀, (∑ᶠ p₁, a.val p₁ * m p₁ p₀) * m' p₀ p₂ =
        ∑ᶠ p₀, ∑ᶠ p₁, a.val p₁ * m p₁ p₀ * m' p₀ p₂ :=
      finsum_congr fun p₀ => finsum_mul' _ _ (finite_support_mul_kernelMap hm a p₀)
    _ = ∑ᶠ p₁, ∑ᶠ p₀, a.val p₁ * m p₁ p₀ * m' p₀ p₂ :=
      finsum_comm (finite_support_mul_mul hm hmfin hm' a p₂)
    _ = ∑ᶠ p₁, a.val p₁ * ∑ᶠ p₀, m p₁ p₀ * m' p₀ p₂ := finsum_congr fun p₁ => by
      rw [mul_finsum' _ _ (finite_support_mul_kernelMap hm' ⟨m p₁, hmfin p₁⟩ p₂)]
      exact finsum_congr fun p₀ => mul_assoc _ _ _

/-- **Composition of kernel maps**, as an equation of linear maps. -/
theorem kernelMap_comp {C'' : ℝ}
    (hmm' : ∀ p₁ p₂, kernelComp m m' p₁ p₂ ≠ 0 → F₂ p₂ ≤ F₁ p₁ + C'')
    (hmmfin' : ∀ p₁, kernelComp m m' p₁ ∈ NovikovModule R F₂) :
    kernelMap hm' hmfin' ∘ₗ kernelMap hm hmfin = kernelMap hmm' hmmfin' :=
  LinearMap.ext (kernelMap_kernelMap hm hmfin hm' hmfin' hmm' hmmfin')

/-- **Two composites of kernel maps are equal exactly when the composite kernels are.** The
intermediate generators of the two composites may be different. For a map `Φ` between two complexes
whose differentials `δ₁` and `δ₀` are given by kernels, this turns the equation `Φ ∘ δ₁ = δ₀ ∘ Φ` of
a chain map into an identity between matrix coefficients. -/
theorem kernelMap_comp_eq_kernelMap_comp_iff {S₀' : Type*} {F₀' : S₀' → ℝ} {D D' : ℝ}
    {l : S₁ → S₀' → R} {l' : S₀' → S₂ → R}
    (hl : ∀ p₁ p₀, l p₁ p₀ ≠ 0 → F₀' p₀ ≤ F₁ p₁ + D) (hlfin : ∀ p₁, l p₁ ∈ NovikovModule R F₀')
    (hl' : ∀ p₀ p₂, l' p₀ p₂ ≠ 0 → F₂ p₂ ≤ F₀' p₀ + D')
    (hlfin' : ∀ p₀, l' p₀ ∈ NovikovModule R F₂) :
    kernelMap hm' hmfin' ∘ₗ kernelMap hm hmfin = kernelMap hl' hlfin' ∘ₗ kernelMap hl hlfin ↔
      kernelComp m m' = kernelComp l l' := by
  rw [kernelMap_comp hm hmfin hm' hmfin' (C'' := C + C')
      (fun p₁ p₂ h ↦ by linarith [potential_le_of_kernelComp_ne_zero (hm p₁) (hm' · p₂) h])
      fun p₁ ↦ kernelComp_mem hm' hmfin' (hmfin p₁),
    kernelMap_comp hl hlfin hl' hlfin' (C'' := D + D')
      (fun p₁ p₂ h ↦ by linarith [potential_le_of_kernelComp_ne_zero (hl p₁) (hl' · p₂) h])
      fun p₁ ↦ kernelComp_mem hl' hlfin' (hlfin p₁), kernelMap_inj]

end Comp

section Homotopy

variable {R S₁ S₀ : Type*} [Ring R] {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ}
  {C C' Ck C₁ C₀ : ℝ} {m m' k : S₁ → S₀ → R} {δ₁ : S₁ → S₁ → R} {δ₀ : S₀ → S₀ → R}

/-- **Chain homotopies from kernel homotopies.** Let `δ₁` and `δ₀` be kernels on the input and
the output generators. If a kernel `k` is a kernel homotopy between kernels `m` and `m'`,
`m - m' = k δ₀ + δ₁ k` as composite kernels, then its kernel map `K` is a homotopy between their
maps: `m a - m' a = δ₀ (K a) + K (δ₁ a)` for every completed combination `a`. Continuation maps
compared by a one-parameter family of Floer data are related in this way. -/
theorem kernelMap_sub_kernelMap
    (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C) (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀)
    (hm' : ∀ p₁ p₀, m' p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C')
    (hmfin' : ∀ p₁, m' p₁ ∈ NovikovModule R F₀)
    (hk : ∀ p₁ p₀, k p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + Ck) (hkfin : ∀ p₁, k p₁ ∈ NovikovModule R F₀)
    (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + C₁) (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
    (hδ₀ : ∀ p q, δ₀ p q ≠ 0 → F₀ q ≤ F₀ p + C₀) (hδ₀fin : ∀ p, δ₀ p ∈ NovikovModule R F₀)
    (hmk : ∀ p₁ p₀, m p₁ p₀ - m' p₁ p₀ = kernelComp k δ₀ p₁ p₀ + kernelComp δ₁ k p₁ p₀)
    (a : NovikovModule R F₁) :
    kernelMap hm hmfin a - kernelMap hm' hmfin' a =
      kernelMap hδ₀ hδ₀fin (kernelMap hk hkfin a) +
        kernelMap hk hkfin (kernelMap hδ₁ hδ₁fin a) := by
  -- Both composites with the homotopy kernel are supported kernels.
  have hkδ (p₁ : S₁) (p₀ : S₀) (h : kernelComp k δ₀ p₁ p₀ ≠ 0) : F₀ p₀ ≤ F₁ p₁ + (Ck + C₀) := by
    linarith [potential_le_of_kernelComp_ne_zero (hk p₁) (hδ₀ · p₀) h]
  have hδk (p₁ : S₁) (p₀ : S₀) (h : kernelComp δ₁ k p₁ p₀ ≠ 0) : F₀ p₀ ≤ F₁ p₁ + (C₁ + Ck) := by
    linarith [potential_le_of_kernelComp_ne_zero (hδ₁ p₁) (hk · p₀) h]
  rw [kernelMap_kernelMap hk hkfin hδ₀ hδ₀fin hkδ fun p₁ => kernelComp_mem hδ₀ hδ₀fin (hkfin p₁),
    kernelMap_kernelMap hδ₁ hδ₁fin hk hkfin hδk fun p₁ => kernelComp_mem hk hkfin (hδ₁fin p₁)]
  -- All four maps are kernel maps on the same completed module, so it suffices to compare the
  -- kernels, which is the hypothesis.
  ext p₀
  simp only [Submodule.coe_sub, Submodule.coe_add, Pi.sub_apply, Pi.add_apply,
    kernelMap_apply_val]
  rw [← finsum_sub_distrib (finite_support_mul_kernelMap hm _ p₀)
      (finite_support_mul_kernelMap hm' _ p₀),
    ← finsum_add_distrib (finite_support_mul_kernelMap hkδ _ p₀)
      (finite_support_mul_kernelMap hδk _ p₀)]
  exact finsum_congr fun p₁ => by rw [← mul_sub, hmk, mul_add]

end Homotopy

section Torsor

variable {R H ι₁ ι₀ : Type*} [Semiring R] [AddGroup H] {N : H →+ ℝ}
  {P₁ : ι₁ → Type*} {P₀ : ι₀ → Type*} [∀ i, AddTorsor H (P₁ i)] [∀ k, AddTorsor H (P₀ k)]
  {F₁ : (Σ i, P₁ i) → ℝ} {F₀ : (Σ k, P₀ k) → ℝ}
  (hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h)
  (hF₀ : ∀ k h (p : P₀ k), F₀ ⟨k, h +ᵥ p⟩ = F₀ ⟨k, p⟩ - N h)

/-- In lift coordinates, a completed combination given by an invariant one-input kernel `m`,
`c(p₀) = ∑ a(p₁) m(p₁, p₀)`, is given by the matrix of Novikov series of `m` in the reference
generators: `cₖ = ∑ᵢ aᵢ Mᵢₖ`. -/
theorem coordinates_eq_sum_mul [Fintype ι₁] [Finite ι₀]
    {m : (Σ i, P₁ i) → (Σ k, P₀ k) → R} (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀)
    (hm : ∀ (g : H) i (p₁ : P₁ i) k (p₀ : P₀ k), m ⟨i, g +ᵥ p₁⟩ ⟨k, g +ᵥ p₀⟩ = m ⟨i, p₁⟩ ⟨k, p₀⟩)
    (r₁ : ∀ i, P₁ i) (r₀ : ∀ k, P₀ k) {a : NovikovModule R F₁} {c : NovikovModule R F₀}
    (hc : ∀ p₀, c.val p₀ = ∑ᶠ p₁, a.val p₁ * m p₁ p₀) (k : ι₀) :
    coordinates hF₀ r₀ c k =
      ∑ i, coordinates hF₁ r₁ a i * coordinates hF₀ r₀ ⟨m ⟨i, r₁ i⟩, hmfin _⟩ k := by
  classical
  -- The pairs of exponents contributing to the coefficient at `h` on the right are sent
  -- injectively by `g` onto input generators covering the support of the left side, and
  -- invariance of the kernel matches the summands.
  ext h
  set x := coordinates hF₁ r₁ a
  set M : ι₁ → NovikovSeries R H N := fun i => coordinates hF₀ r₀ ⟨m ⟨i, r₁ i⟩, hmfin _⟩ k
  have hM (i : ι₁) (v : H) : (M i).coeff v = m ⟨i, r₁ i⟩ ⟨k, v +ᵥ r₀ k⟩ :=
    coordinates_coeff hF₀ r₀ _ k v
  let T : ι₁ → Finset (H × H) := fun i =>
    (NovikovSeries.finite_setOf_add_eq (x i) (M i) h).toFinset
  have hT (i : ι₁) (t : H × H) :
      t ∈ T i ↔ t.1 + t.2 = h ∧ (x i).coeff t.1 ≠ 0 ∧ (M i).coeff t.2 ≠ 0 :=
    Set.Finite.mem_toFinset _
  let g : (Σ _ : ι₁, H × H) → Σ i, P₁ i := fun u => ⟨u.1, u.2.1 +ᵥ r₁ u.1⟩
  have hR : (∑ i, x i * M i).coeff h =
      ∑ u ∈ Finset.univ.sigma T, (x u.1).coeff u.2.1 * (M u.1).coeff u.2.2 := by
    rw [Finset.sum_sigma]
    simp only [NovikovSeries.coeff_sum, NovikovSeries.coeff_mul, T]
  have hs : (support fun p₁ => a.val p₁ * m p₁ ⟨k, h +ᵥ r₀ k⟩) ⊆
      ↑((Finset.univ.sigma T).image g) := by
    rintro ⟨i, p⟩ hp
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨i, (p -ᵥ r₁ i, -(p -ᵥ r₁ i) + h)⟩,
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, (hT _ _).2 ⟨add_neg_cancel_left _ _, ?_, ?_⟩⟩, ?_⟩)
    · simpa [x] using left_ne_zero_of_mul hp
    · rw [hM, ← hm (p -ᵥ r₁ i), vsub_vadd, ← add_vadd, add_neg_cancel_left]
      exact right_ne_zero_of_mul hp
    · simp [g]
  have hinj : Set.InjOn g (Finset.univ.sigma T) := by
    rintro ⟨i, ⟨u, v⟩⟩ hu ⟨i', ⟨u', v'⟩⟩ hu' he
    simp only [g, Sigma.mk.inj_iff] at he
    obtain ⟨rfl, e⟩ := he
    obtain rfl := vadd_right_injective _ (eq_of_heq e)
    have s := ((hT _ _).1 (Finset.mem_sigma.1 hu).2).1
    have s' := ((hT _ _).1 (Finset.mem_sigma.1 hu').2).1
    obtain rfl : v = v' := add_left_cancel (s.trans s'.symm)
    rfl
  rw [coordinates_coeff, hc, finsum_eq_sum_of_support_subset _ hs, Finset.sum_image hinj, hR]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨i, ⟨u, v⟩⟩ := u
  have s := ((hT _ _).1 (Finset.mem_sigma.1 hu).2).1
  rw [hM, ← hm u i (r₁ i) k (v +ᵥ r₀ k), ← add_vadd, s]
  simp only [g, x, coordinates_coeff]

variable {C : ℝ} {m : (Σ i, P₁ i) → (Σ k, P₀ k) → R}
  (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
  (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀)
  (hminv : ∀ (g : H) i (p₁ : P₁ i) k (p₀ : P₀ k),
    m ⟨i, g +ᵥ p₁⟩ ⟨k, g +ᵥ p₀⟩ = m ⟨i, p₁⟩ ⟨k, p₀⟩)

include hminv in
/-- **The matrix of an invariant kernel map.** In lift coordinates, the map of an invariant
kernel is multiplication by the matrix whose `(i, k)` entry is the Novikov series of coordinates,
in the orbit `k`, of the output of `m` at the reference generator of the orbit `i`. -/
theorem coordinates_kernelMap [Fintype ι₁] [Finite ι₀] (r₁ : ∀ i, P₁ i) (r₀ : ∀ k, P₀ k)
    (a : NovikovModule R F₁) (k : ι₀) :
    coordinates hF₀ r₀ (kernelMap hm hmfin a) k =
      ∑ i, coordinates hF₁ r₁ a i * coordinates hF₀ r₀ ⟨m ⟨i, r₁ i⟩, hmfin _⟩ k :=
  coordinates_eq_sum_mul hF₁ hF₀ hmfin hminv r₁ r₀ (fun _ => rfl) k

include hminv in
/-- **The columns of the matrix of an invariant kernel map.** In the lift coordinates of `r₀`, the
image of the basis vector of the reference lift `r₁ i` is the output of the kernel at the reference
generator `r₁ i`. -/
theorem coordinates_kernelMap_basis [Finite ι₁] [Finite ι₀] (r₁ : ∀ i, P₁ i) (r₀ : ∀ k, P₀ k)
    (i : ι₁) (k : ι₀) :
    letI := module (R := R) hF₁
    coordinates hF₀ r₀ (kernelMap hm hmfin (basis hF₁ r₁ i)) k =
      coordinates hF₀ r₀ ⟨m ⟨i, r₁ i⟩, hmfin _⟩ k := by
  classical
  let := module (R := R) hF₁
  have := Fintype.ofFinite ι₁
  rw [coordinates_kernelMap hF₁ hF₀ hm hmfin hminv r₁ r₀,
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [coordinates_basis, Pi.single_eq_of_ne hj, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h), coordinates_basis, Pi.single_eq_same, one_mul]

include hminv in
/-- The map of an invariant kernel is linear over the Novikov ring, for the Novikov module
structures of `TauCeti.NovikovModule.module`. -/
theorem kernelMap_smul [Finite ι₁] [Finite ι₀] (β : NovikovSeries R H N)
    (a : NovikovModule R F₁) :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₀
    kernelMap hm hmfin (β • a) = β • kernelMap hm hmfin a := by
  let := module (R := R) hF₁
  let := module (R := R) hF₀
  have := Fintype.ofFinite ι₁
  let r₁ := fun i => Classical.arbitrary (P₁ i)
  let r₀ := fun k => Classical.arbitrary (P₀ k)
  refine (coordinates hF₀ r₀).injective (funext fun k => ?_)
  rw [coordinates_smul, Pi.smul_apply, coordinates_kernelMap hF₁ hF₀ hm hmfin hminv r₁ r₀,
    coordinates_kernelMap hF₁ hF₀ hm hmfin hminv r₁ r₀, coordinates_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The map of an invariant kernel, as a linear map over the Novikov ring, for the Novikov module
structures of `TauCeti.NovikovModule.module`. -/
def novikovKernelMap [Finite ι₁] [Finite ι₀] :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₀
    NovikovModule R F₁ →ₗ[NovikovSeries R H N] NovikovModule R F₀ :=
  letI := module (R := R) hF₁
  letI := module (R := R) hF₀
  { toFun := kernelMap hm hmfin
    map_add' := map_add _
    map_smul' := kernelMap_smul hF₁ hF₀ hm hmfin hminv }

/-- The Novikov-linear map evaluates to the map of the kernel. -/
@[simp]
theorem novikovKernelMap_apply [Finite ι₁] [Finite ι₀] (a : NovikovModule R F₁) :
    novikovKernelMap hF₁ hF₀ hm hmfin hminv a = kernelMap hm hmfin a :=
  (rfl)

end Torsor

end NovikovModule

end TauCeti
