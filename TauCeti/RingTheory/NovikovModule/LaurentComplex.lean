/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.Algebra.Homology.Periodic.Unfold
public import TauCeti.RingTheory.NovikovModule.Specialization

import TauCeti.Algebra.Torsor.Sigma

/-!
# The integer-graded complex of finite combinations of a kernel

Let `m : S₁ → S₀ → R` be a kernel whose rows `m p` are finite combinations. It acts on finite
combinations of generators by `a ↦ ∑ₚ a(p) m(p, ·)` (`TauCeti.NovikovModule.finsuppKernelMap`),
and composites of these maps are given by composites of kernels
(`TauCeti.NovikovModule.finsuppKernelMap_comp`). Grade the generators by integer degrees
`d : S → ℤ`. A kernel `δ` raising degrees by one with `δ ∘ δ = 0` as a composite kernel then gives
a cochain complex of `R`-modules, whose term of degree `n` is the module of finite combinations of
the generators of degree `n` (`TauCeti.NovikovModule.finsuppKernelComplex`). Kernels of degree `0`
commuting with the differentials give chain maps, and kernels of degree `-1` give homotopies, so
kernels inverse to each other up to kernel homotopies give a homotopy equivalence
(`TauCeti.NovikovModule.finsuppKernelComplexHomotopyEquiv`). No finiteness of the set of
generators is assumed.

For the Laurent kernels of the finite Laurent model, on generators `Σ i, P i` with each `P i` a
torsor under a group `H` of periods, this is the *finite Laurent complex*. In it a generator `p` and
its translates `g +ᵥ p` are distinct generators, of degrees `d p` and `φ g + d p` when translating
by a period `g` shifts degrees by `φ g`. Its cyclic specialization `t ↦ 1`
(`TauCeti.NovikovModule.cyclicComplex`) identifies them and is graded modulo `n`. Suppose that
`φ : H →+ ℤ` is injective with image `nℤ`. Then each orbit `P i` meets the degree `m` exactly when
its degree modulo `n` is `m` modulo `n`, and then in exactly one generator
(`TauCeti.NovikovModule.existsUnique_degree_eq`). So the finite Laurent complex is the unfolding
of the cyclic complex along the integers (`TauCeti.NovikovModule.finsuppKernelComplexIsoUnfold`),
and its homology in degree `m` is the homology of the cyclic complex in degree `m` modulo `n`
(`TauCeti.NovikovModule.finsuppKernelComplexHomologyIso`).

In capped Hamiltonian Floer theory on a positively monotone target, the generators are the capped
contractible periodic orbits, `H` is the period group, `φ` is twice the first Chern number and `n`
is twice the minimal Chern number. The Floer differential, continuation maps, PSS maps and their
homotopies are Laurent kernels, and the finite Laurent complex is the Floer complex over the group
ring `R[H]` with its integer grading, before completion and before the specialization `t ↦ 1`.

## Main definitions

* `TauCeti.NovikovModule.finsuppKernelMap`: the map of finite combinations given by a kernel with
  finite rows.
* `TauCeti.NovikovModule.finsuppKernelComplex`: the integer-graded complex of finite combinations
  of a differential kernel.
* `TauCeti.NovikovModule.finsuppKernelComplexHom`,
  `TauCeti.NovikovModule.finsuppKernelComplexHomotopy`: the chain maps and homotopies given by
  kernels.
* `TauCeti.NovikovModule.finsuppKernelComplexHomotopyEquiv`: the homotopy equivalence given by
  kernels inverse to each other up to kernel homotopies.
* `TauCeti.NovikovModule.finsuppKernelComplexIsoUnfold`: the finite Laurent complex is the
  unfolding of its cyclic specialization.

## Main results

* `TauCeti.NovikovModule.finsuppKernelMap_comp`: composition of maps is composition of kernels.
* `TauCeti.NovikovModule.existsUnique_degree_eq`: an orbit meets a degree congruent to its degree
  modulo `n` in exactly one generator.
* `TauCeti.NovikovModule.finsuppKernelComplexHomologyIso`: the homology of the finite Laurent
  complex in degree `m` is the homology of the cyclic complex in degree `m` modulo `n`.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*,
  IAS/Park City Math. Ser. 7 (1999), 143–229.
-/

public section

noncomputable section

open Function CategoryTheory

namespace TauCeti

namespace NovikovModule

section FinsuppKernelMap

variable {R S₁ S₂ S₀ : Type*} [Semiring R]

/-- The map of finite combinations given by a kernel `m` whose rows are finite combinations: it
sends `a` to `∑ₚ a(p) m(p, ·)`, and in particular the generator `p` to the row `m p`
(`TauCeti.NovikovModule.finsuppKernelMap_single`). -/
def finsuppKernelMap (m : S₁ → S₀ → R) (hm : ∀ p, (support (m p)).Finite) :
    (S₁ →₀ R) →ₗ[R] (S₀ →₀ R) :=
  Finsupp.linearCombination R fun p ↦ Finsupp.ofSupportFinite (m p) (hm p)

variable {m : S₁ → S₀ → R} {hm : ∀ p, (support (m p)).Finite}

/-- The map of a kernel sends a multiple of a generator to the same multiple of its row. -/
@[simp]
theorem finsuppKernelMap_single (p : S₁) (r : R) :
    finsuppKernelMap m hm (Finsupp.single p r) = r • Finsupp.ofSupportFinite (m p) (hm p) :=
  Finsupp.linearCombination_single R r p

/-- The coefficient of `q` in the image of `a` is `∑ₚ a(p) m(p, q)`. -/
theorem finsuppKernelMap_apply (a : S₁ →₀ R) (q : S₀) :
    finsuppKernelMap m hm a q = ∑ᶠ p, a p * m p q := by
  rw [finsuppKernelMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.ofSupportFinite_coe, smul_eq_mul]
  exact (finsum_eq_sum_of_support_subset _ fun p hp ↦ Finsupp.mem_support_iff.2
    (left_ne_zero_of_mul (Function.mem_support.1 hp))).symm

/-- **Composition of maps is composition of kernels.** -/
theorem finsuppKernelMap_comp {m' : S₀ → S₂ → R} (hm' : ∀ p, (support (m' p)).Finite) :
    finsuppKernelMap m' hm' ∘ₗ finsuppKernelMap m hm =
      finsuppKernelMap (kernelComp m m') fun _ ↦ finite_support_kernelComp (hm _) hm' := by
  refine Finsupp.lhom_ext fun p r ↦ Finsupp.ext fun q ↦ ?_
  rw [LinearMap.comp_apply, finsuppKernelMap_single, finsuppKernelMap_single, map_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, finsuppKernelMap_apply]
  simp only [Finsupp.ofSupportFinite_coe, kernelComp_apply]

/-- **Composition of maps is composition of kernels**, on a finite combination. -/
theorem finsuppKernelMap_finsuppKernelMap {m' : S₀ → S₂ → R}
    (hm' : ∀ p, (support (m' p)).Finite) (a : S₁ →₀ R) :
    finsuppKernelMap m' hm' (finsuppKernelMap m hm a) =
      finsuppKernelMap (kernelComp m m') (fun _ ↦ finite_support_kernelComp (hm _) hm') a :=
  LinearMap.congr_fun (finsuppKernelMap_comp hm') a

/-- The map of a kernel depends only on the kernel, not on the proof that its rows are finite. -/
theorem finsuppKernelMap_congr {m' : S₁ → S₀ → R} {hm' : ∀ p, (support (m' p)).Finite}
    (h : ∀ p q, m p q = m' p q) : finsuppKernelMap m hm = finsuppKernelMap m' hm' := by
  obtain rfl : m = m' := funext fun p ↦ funext (h p)
  rfl

/-- The map of a sum of kernels is the sum of their maps. -/
theorem finsuppKernelMap_add {m' : S₁ → S₀ → R} (hm' : ∀ p, (support (m' p)).Finite) :
    finsuppKernelMap (m + m') (fun p ↦ ((hm p).union (hm' p)).subset (support_add _ _)) =
      finsuppKernelMap m hm + finsuppKernelMap m' hm' := by
  refine Finsupp.lhom_ext fun p r ↦ Finsupp.ext fun q ↦ ?_
  simp [Finsupp.ofSupportFinite_coe, mul_add]

/-- The identity kernel gives the identity map. -/
theorem finsuppKernelMap_ite_eq [DecidableEq S₁] :
    finsuppKernelMap (fun p q : S₁ ↦ if p = q then (1 : R) else 0)
      (finite_support_diagonal fun _ ↦ 1) = LinearMap.id := by
  refine Finsupp.lhom_ext fun p r ↦ Finsupp.ext fun q ↦ ?_
  simp [Finsupp.ofSupportFinite_coe, Finsupp.single_apply]

/-- A kernel of degree `c` sends finite combinations of generators of degree `a` to finite
combinations of generators of degree `a + c`. -/
theorem isHomogeneous_finsuppKernelMap {d₁ : S₁ → ℤ} {d₀ : S₀ → ℤ} {c : ℤ}
    (hmd : ∀ p q, m p q ≠ 0 → d₀ q = d₁ p + c) :
    LinearMap.IsHomogeneous (finsuppKernelMap m hm)
      (fun a ↦ Finsupp.supported R R {p | d₁ p = a})
      (fun a ↦ Finsupp.supported R R {q | d₀ q = a}) c := by
  rw [LinearMap.isHomogeneous_def]
  intro a x hx
  rw [Finsupp.mem_supported'] at hx ⊢
  intro q hq
  rw [finsuppKernelMap_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
  by_cases hp : d₁ p = a
  · by_cases hpq : m p q = 0
    · rw [hpq, mul_zero]
    · exact (hq (show d₀ q = a + c by rw [hmd p q hpq, hp])).elim
  · rw [hx p hp, zero_mul]

end FinsuppKernelMap

section Sub

variable {R S₁ S₀ : Type*} [Ring R] {m m' k : S₁ → S₀ → R} {δ₁ : S₁ → S₁ → R}
  {δ₀ : S₀ → S₀ → R}

/-- **Chain homotopies from kernel homotopies.** If a kernel `k` is a kernel homotopy between
kernels `m` and `m'`, `m - m' = k δ₀ + δ₁ k` as composite kernels, then its map is a homotopy
between their maps on finite combinations: `m a - m' a = δ₀ (k a) + k (δ₁ a)`. -/
theorem finsuppKernelMap_sub_finsuppKernelMap (hm : ∀ p, (support (m p)).Finite)
    (hm' : ∀ p, (support (m' p)).Finite) (hk : ∀ p, (support (k p)).Finite)
    (hδ₁ : ∀ p, (support (δ₁ p)).Finite) (hδ₀ : ∀ p, (support (δ₀ p)).Finite)
    (hmk : ∀ p q, m p q - m' p q = kernelComp k δ₀ p q + kernelComp δ₁ k p q) (a : S₁ →₀ R) :
    finsuppKernelMap m hm a - finsuppKernelMap m' hm' a =
      finsuppKernelMap δ₀ hδ₀ (finsuppKernelMap k hk a) +
        finsuppKernelMap k hk (finsuppKernelMap δ₁ hδ₁ a) := by
  rw [finsuppKernelMap_finsuppKernelMap, finsuppKernelMap_finsuppKernelMap, ← LinearMap.sub_apply,
    ← LinearMap.add_apply]
  refine LinearMap.congr_fun (Finsupp.lhom_ext fun p r ↦ Finsupp.ext fun q ↦ ?_) a
  simp [Finsupp.ofSupportFinite_coe, ← mul_sub, ← mul_add, hmk]

end Sub

section Complex

universe u v

variable {R : Type u} [Ring R] {S : Type v} {d : S → ℤ} {δ : S → S → R}
  {hδ : ∀ p, (support (δ p)).Finite} {hδd : ∀ p q, δ p q ≠ 0 → d q = d p + 1}
  {hδδ : ∀ p q, kernelComp δ δ p q = 0}

variable (R d δ hδ hδd hδδ) in
/-- The complex of finite combinations of a differential kernel `δ`, a kernel with finite rows
raising the integer degrees `d` by one with `δ ∘ δ = 0` as a composite kernel: its term of degree
`n` is the module of finite combinations of the generators of degree `n`, and its differential is
the map of `δ` (`TauCeti.NovikovModule.finsuppKernelComplexXEquiv_d`). For a Laurent differential
on a finite union of torsors under a group of periods this is the finite Laurent complex, with its
integer grading. -/
def finsuppKernelComplex : CochainComplex (ModuleCat.{max u v} R) ℤ :=
  gradedCochainComplex (fun n ↦ Finsupp.supported R R {p | d p = n}) (finsuppKernelMap δ hδ)
    (isHomogeneous_finsuppKernelMap hδd) fun _ x ↦ by
      rw [finsuppKernelMap_finsuppKernelMap]
      ext q
      simp [finsuppKernelMap_apply, hδδ]

variable (R d δ hδ hδd hδδ) in
/-- The term of degree `n` of the complex of finite combinations is the module of finite
combinations of the generators of degree `n`. -/
def finsuppKernelComplexXEquiv (n : ℤ) :
    (finsuppKernelComplex R d δ hδ hδd hδδ).X n ≃ₗ[R] Finsupp.supported R R {p | d p = n} :=
  gradedCochainComplexXEquiv n

/-- The differential of the complex of finite combinations is the map of the kernel. -/
theorem finsuppKernelComplexXEquiv_d {n n' : ℤ} (h : n + 1 = n')
    (x : (finsuppKernelComplex R d δ hδ hδd hδδ).X n) :
    (finsuppKernelComplexXEquiv R d δ hδ hδd hδδ n'
      (((finsuppKernelComplex R d δ hδ hδd hδδ).d n n').hom x) : S →₀ R) =
      finsuppKernelMap δ hδ (finsuppKernelComplexXEquiv R d δ hδ hδd hδδ n x) :=
  gradedCochainComplexXEquiv_d_of_add_one_eq h x

end Complex

section Maps

universe u v

variable {R : Type u} [Ring R] {S₁ S₀ : Type v}
  {d₁ : S₁ → ℤ} {δ₁ : S₁ → S₁ → R} {hδ₁ : ∀ p, (support (δ₁ p)).Finite}
  {hδ₁d : ∀ p q, δ₁ p q ≠ 0 → d₁ q = d₁ p + 1} {hδδ₁ : ∀ p q, kernelComp δ₁ δ₁ p q = 0}
  {d₀ : S₀ → ℤ} {δ₀ : S₀ → S₀ → R} {hδ₀ : ∀ p, (support (δ₀ p)).Finite}
  {hδ₀d : ∀ p q, δ₀ p q ≠ 0 → d₀ q = d₀ p + 1} {hδδ₀ : ∀ p q, kernelComp δ₀ δ₀ p q = 0}

/-- The chain map of a kernel `Φ` with finite rows which preserves degrees and commutes with the
differentials as composite kernels, `δ₁ Φ = Φ δ₀`: in each degree it is the map of `Φ`
(`TauCeti.NovikovModule.finsuppKernelComplexXEquiv_finsuppKernelComplexHom_f`). -/
def finsuppKernelComplexHom (Φ : S₁ → S₀ → R) (hΦ : ∀ p, (support (Φ p)).Finite)
    (hΦd : ∀ p q, Φ p q ≠ 0 → d₀ q = d₁ p)
    (hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q) :
    finsuppKernelComplex R d₁ δ₁ hδ₁ hδ₁d hδδ₁ ⟶ finsuppKernelComplex R d₀ δ₀ hδ₀ hδ₀d hδδ₀ :=
  gradedCochainComplexHom (finsuppKernelMap Φ hΦ)
    (isHomogeneous_finsuppKernelMap fun p q h ↦ (hΦd p q h).trans (add_zero _).symm)
    fun _ x ↦ by
      rw [finsuppKernelMap_finsuppKernelMap, finsuppKernelMap_finsuppKernelMap]
      exact LinearMap.congr_fun (finsuppKernelMap_congr fun p q ↦ (hΦδ p q).symm) _

/-- In each degree, the chain map of a kernel is the map of the kernel. -/
theorem finsuppKernelComplexXEquiv_finsuppKernelComplexHom_f {Φ : S₁ → S₀ → R}
    {hΦ : ∀ p, (support (Φ p)).Finite} {hΦd : ∀ p q, Φ p q ≠ 0 → d₀ q = d₁ p}
    {hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q} (n : ℤ)
    (x : (finsuppKernelComplex R d₁ δ₁ hδ₁ hδ₁d hδδ₁).X n) :
    (finsuppKernelComplexXEquiv R d₀ δ₀ hδ₀ hδ₀d hδδ₀ n
      (((finsuppKernelComplexHom Φ hΦ hΦd hΦδ).f n).hom x) : S₀ →₀ R) =
      finsuppKernelMap Φ hΦ (finsuppKernelComplexXEquiv R d₁ δ₁ hδ₁ hδ₁d hδδ₁ n x) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n x

/-- The homotopy given by a kernel `K` with finite rows lowering degrees by one which is a kernel
homotopy between chain kernels `Φ` and `Ψ`, `Φ - Ψ = K δ₀ + δ₁ K` as composite kernels: in each
degree it is the map of `K`. -/
def finsuppKernelComplexHomotopy {Φ Ψ : S₁ → S₀ → R} {hΦ : ∀ p, (support (Φ p)).Finite}
    {hΦd : ∀ p q, Φ p q ≠ 0 → d₀ q = d₁ p}
    {hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q}
    {hΨ : ∀ p, (support (Ψ p)).Finite} {hΨd : ∀ p q, Ψ p q ≠ 0 → d₀ q = d₁ p}
    {hΨδ : ∀ p q, kernelComp δ₁ Ψ p q = kernelComp Ψ δ₀ p q} (K : S₁ → S₀ → R)
    (hK : ∀ p, (support (K p)).Finite) (hKd : ∀ p q, K p q ≠ 0 → d₀ q = d₁ p - 1)
    (hΦΨ : ∀ p q, Φ p q - Ψ p q = kernelComp K δ₀ p q + kernelComp δ₁ K p q) :
    Homotopy (finsuppKernelComplexHom (hδ₁ := hδ₁) (hδ₁d := hδ₁d) (hδδ₁ := hδδ₁) (hδ₀ := hδ₀)
        (hδ₀d := hδ₀d) (hδδ₀ := hδδ₀) Φ hΦ hΦd hΦδ)
      (finsuppKernelComplexHom Ψ hΨ hΨd hΨδ) :=
  gradedCochainComplexHomotopy _ _ _ _ (finsuppKernelMap K hK)
    (isHomogeneous_finsuppKernelMap fun p q h ↦ by rw [hKd p q h, sub_eq_add_neg]) fun _ x ↦
      sub_eq_iff_eq_add.1 (finsuppKernelMap_sub_finsuppKernelMap hΦ hΨ hK hδ₁ hδ₀ hΦΨ x)

/-- Composition of the chain maps of kernels is the chain map of the composite kernel. -/
theorem finsuppKernelComplexHom_comp {Φ : S₁ → S₀ → R} {hΦ : ∀ p, (support (Φ p)).Finite}
    {hΦd : ∀ p q, Φ p q ≠ 0 → d₀ q = d₁ p}
    {hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q} {Ψ : S₀ → S₁ → R}
    {hΨ : ∀ p, (support (Ψ p)).Finite} {hΨd : ∀ p q, Ψ p q ≠ 0 → d₁ q = d₀ p}
    {hΨδ : ∀ p q, kernelComp δ₀ Ψ p q = kernelComp Ψ δ₁ p q}
    (hΦΨd : ∀ p q, kernelComp Φ Ψ p q ≠ 0 → d₁ q = d₁ p)
    (hΦΨδ : ∀ p q, kernelComp δ₁ (kernelComp Φ Ψ) p q = kernelComp (kernelComp Φ Ψ) δ₁ p q) :
    finsuppKernelComplexHom (hδ₁ := hδ₁) (hδ₁d := hδ₁d) (hδδ₁ := hδδ₁) (hδ₀ := hδ₀)
        (hδ₀d := hδ₀d) (hδδ₀ := hδδ₀) Φ hΦ hΦd hΦδ ≫
      finsuppKernelComplexHom (hδ₀ := hδ₁) (hδ₀d := hδ₁d) (hδδ₀ := hδδ₁) Ψ hΨ hΨd hΨδ =
      finsuppKernelComplexHom (kernelComp Φ Ψ) (fun _ ↦ finite_support_kernelComp (hΦ _) hΨ)
        hΦΨd hΦΨδ :=
  gradedCochainComplex_hom_ext fun n x ↦ by
    simp only [HomologicalComplex.comp_f]
    exact (finsuppKernelComplexXEquiv_finsuppKernelComplexHom_f n _).trans
      ((congrArg _ (finsuppKernelComplexXEquiv_finsuppKernelComplexHom_f n x)).trans
        ((finsuppKernelMap_finsuppKernelMap hΨ _).trans
          (finsuppKernelComplexXEquiv_finsuppKernelComplexHom_f n x).symm))

/-- The chain map of the identity kernel is the identity. -/
@[simp]
theorem finsuppKernelComplexHom_ite_eq [DecidableEq S₁]
    {hd : ∀ p q, (if p = q then (1 : R) else 0) ≠ 0 → d₁ q = d₁ p}
    {hδ : ∀ p q, kernelComp δ₁ (fun p q ↦ if p = q then (1 : R) else 0) p q =
      kernelComp (fun p q ↦ if p = q then (1 : R) else 0) δ₁ p q} :
    finsuppKernelComplexHom (fun p q ↦ if p = q then (1 : R) else 0)
      (finite_support_diagonal fun _ ↦ 1) hd hδ = 𝟙 (finsuppKernelComplex R d₁ δ₁ hδ₁ hδ₁d hδδ₁) :=
  gradedCochainComplex_hom_ext fun n x ↦
    (finsuppKernelComplexXEquiv_finsuppKernelComplexHom_f n x).trans
      (by rw [finsuppKernelMap_ite_eq]; rfl)

variable [DecidableEq S₁] [DecidableEq S₀]

/-- **The homotopy equivalence given by kernels.** Chain kernels `Φ` and `Ψ` of degree `0`
between differential kernels `δ₁` and `δ₀`, inverse to each other up to kernel homotopies `K` and
`K'` of degree `-1`, `Φ Ψ - 1 = K δ₁ + δ₁ K` and `Ψ Φ - 1 = K' δ₀ + δ₀ K'` as composite kernels,
give a homotopy equivalence of the complexes of finite combinations, whose maps are the chain maps
of `Φ` and `Ψ`. These are the hypotheses of the cyclic specialization
`TauCeti.NovikovModule.cyclicComplexHomotopyEquiv`, without the invariance under periods. -/
def finsuppKernelComplexHomotopyEquiv (Φ : S₁ → S₀ → R) (Ψ : S₀ → S₁ → R)
    (K : S₁ → S₁ → R) (K' : S₀ → S₀ → R) (hΦ : ∀ p, (support (Φ p)).Finite)
    (hΨ : ∀ p, (support (Ψ p)).Finite) (hK : ∀ p, (support (K p)).Finite)
    (hK' : ∀ p, (support (K' p)).Finite) (hΦd : ∀ p q, Φ p q ≠ 0 → d₀ q = d₁ p)
    (hΨd : ∀ p q, Ψ p q ≠ 0 → d₁ q = d₀ p) (hKd : ∀ p q, K p q ≠ 0 → d₁ q = d₁ p - 1)
    (hK'd : ∀ p q, K' p q ≠ 0 → d₀ q = d₀ p - 1)
    (hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q)
    (hΨδ : ∀ p q, kernelComp δ₀ Ψ p q = kernelComp Ψ δ₁ p q)
    (hΦΨ : ∀ p q, kernelComp Φ Ψ p q - (if p = q then 1 else 0) =
      kernelComp K δ₁ p q + kernelComp δ₁ K p q)
    (hΨΦ : ∀ p q, kernelComp Ψ Φ p q - (if p = q then 1 else 0) =
      kernelComp K' δ₀ p q + kernelComp δ₀ K' p q) :
    HomotopyEquiv (finsuppKernelComplex R d₁ δ₁ hδ₁ hδ₁d hδδ₁)
      (finsuppKernelComplex R d₀ δ₀ hδ₀ hδ₀d hδδ₀) where
  hom := finsuppKernelComplexHom Φ hΦ hΦd hΦδ
  inv := finsuppKernelComplexHom Ψ hΨ hΨd hΨδ
  homotopyHomInvId :=
    (Homotopy.ofEq (gradedCochainComplexHom_comp _ _ _ _ _ _).symm).trans
      ((gradedCochainComplexHomotopy _ _ _ _ (finsuppKernelMap K hK)
        (isHomogeneous_finsuppKernelMap fun p q h ↦ by rw [hKd p q h, sub_eq_add_neg])
        fun _ x ↦ by
          have h := finsuppKernelMap_sub_finsuppKernelMap
            (fun p ↦ finite_support_kernelComp (hΦ p) hΨ) (finite_support_diagonal fun _ ↦ 1) hK hδ₁
            hδ₁ hΦΨ x
          rw [finsuppKernelMap_ite_eq, LinearMap.id_apply] at h
          rw [LinearMap.comp_apply, LinearMap.id_apply, ← sub_eq_iff_eq_add,
            finsuppKernelMap_finsuppKernelMap, h]).trans
        (Homotopy.ofEq gradedCochainComplexHom_id))
  homotopyInvHomId :=
    (Homotopy.ofEq (gradedCochainComplexHom_comp _ _ _ _ _ _).symm).trans
      ((gradedCochainComplexHomotopy _ _ _ _ (finsuppKernelMap K' hK')
        (isHomogeneous_finsuppKernelMap fun p q h ↦ by rw [hK'd p q h, sub_eq_add_neg])
        fun _ x ↦ by
          have h := finsuppKernelMap_sub_finsuppKernelMap
            (fun p ↦ finite_support_kernelComp (hΨ p) hΦ) (finite_support_diagonal fun _ ↦ 1) hK'
            hδ₀ hδ₀ hΨΦ x
          rw [finsuppKernelMap_ite_eq, LinearMap.id_apply] at h
          rw [LinearMap.comp_apply, LinearMap.id_apply, ← sub_eq_iff_eq_add,
            finsuppKernelMap_finsuppKernelMap, h]).trans
        (Homotopy.ofEq gradedCochainComplexHom_id))

end Maps

section LaurentKernel

variable {R H ι₁ ι₀ B : Type*} [Zero R] [AddGroup H] [AddGroupWithOne B] {P₁ : ι₁ → Type*}
  {P₀ : ι₀ → Type*} [∀ i, AddTorsor H (P₁ i)] [∀ k, AddTorsor H (P₀ k)]
  {d₁ : (Σ i, P₁ i) → ℤ} {d₀ : (Σ k, P₀ k) → ℤ} {c : ℤ} {m : (Σ i, P₁ i) → (Σ k, P₀ k) → R}

/-- A Laurent kernel for integer degrees is a Laurent kernel for the degrees cast to any additive
group with one, for instance read modulo `n` in `ZMod n`. -/
theorem IsLaurentKernel.intCast (hm : IsLaurentKernel d₁ d₀ c m) {c' : B} (hc : (c : B) = c') :
    IsLaurentKernel (fun p ↦ (d₁ p : B)) (fun q ↦ (d₀ q : B)) c' m where
  apply_vadd_vadd := hm.apply_vadd_vadd
  finite_support := hm.finite_support
  degree_eq p q h := by rw [hm.degree_eq p q h, Int.cast_add, hc]

end LaurentKernel

section Unfold

variable {H ι : Type*} [AddGroup H] {P : ι → Type*} [∀ i, AddTorsor H (P i)] {n : ℕ}
  {φ : H →+ ℤ} {d : (Σ i, P i) → ℤ}

/-- If translating by a period `g` shifts the degrees by `φ g`, a multiple of `n`, then the
degrees read modulo `n` are invariant under the periods. -/
theorem intCast_apply_vadd (hφn : φ.range = AddSubgroup.zmultiples (n : ℤ))
    (hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩) (i : ι) (g : H) (p : P i) :
    ((d ⟨i, g +ᵥ p⟩ : ℤ) : ZMod n) = d ⟨i, p⟩ := by
  have hg : (n : ℤ) ∣ φ g := Int.mem_zmultiples_iff.1 (hφn ▸ AddMonoidHom.mem_range.2 ⟨g, rfl⟩)
  rw [hd, Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 hg, zero_add]

/-- The degree modulo `n` of the orbit of a generator is the degree of the generator modulo `n`,
when translating by periods shifts degrees by multiples of `n`. -/
theorem orbitDegree_intCast_fst (hφn : φ.range = AddSubgroup.zmultiples (n : ℤ))
    (hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩) (p : Σ i, P i) :
    orbitDegree (fun p ↦ (d p : ZMod n)) p.fst = d p :=
  orbitDegree_apply (intCast_apply_vadd hφn hd) p.snd

/-- **One generator in each degree of an orbit.** If translating by a period `g` shifts the
degrees by `φ g`, for an injective `φ : H →+ ℤ` with image `nℤ`, then an orbit meets the degree
`m` in exactly one generator when its degree modulo `n` is `m` modulo `n`. -/
theorem existsUnique_degree_eq (hφ : Injective φ) (hφn : φ.range = AddSubgroup.zmultiples (n : ℤ))
    (hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩) {i : ι} {m : ℤ}
    (hm : orbitDegree (fun p ↦ (d p : ZMod n)) i = m) : ∃! p : P i, d ⟨i, p⟩ = m := by
  set p₀ := Classical.arbitrary (P i)
  obtain ⟨g, hg⟩ : m - d ⟨i, p₀⟩ ∈ φ.range :=
    hφn ▸ Int.mem_zmultiples_iff.2 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1
      ((orbitDegree_intCast_fst hφn hd ⟨i, p₀⟩).symm.trans hm))
  have hgp : d ⟨i, g +ᵥ p₀⟩ = m := by rw [hd, hg, sub_add_cancel]
  exact ⟨g +ᵥ p₀, hgp, fun q hq ↦ TauCeti.AddTorsor.injective_of_forall_vadd_eq_add
    (d := fun x ↦ d ⟨i, x⟩) (hd i) hφ (hq.trans hgp.symm)⟩

/-- The generators of degree `m` correspond to the orbits whose degree is `m` modulo `n`, when
translating by a period `g` shifts degrees by `φ g` for an injective `φ : H →+ ℤ` with image
`nℤ`: a generator goes to its orbit, and an orbit to its unique generator of degree `m`
(`TauCeti.NovikovModule.existsUnique_degree_eq`). -/
def degreeEquivOrbitDegree (hφ : Injective φ) (hφn : φ.range = AddSubgroup.zmultiples (n : ℤ))
    (hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩) (m : ℤ) :
    ({p | d p = m} : Set (Σ i, P i)) ≃ {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = m} where
  toFun p :=
    ⟨p.val.fst, (orbitDegree_intCast_fst hφn hd p.val).trans (congrArg Int.cast p.property)⟩
  invFun i := ⟨⟨i.val, (existsUnique_degree_eq hφ hφn hd i.property).exists.choose⟩,
    (existsUnique_degree_eq hφ hφn hd i.property).exists.choose_spec⟩
  left_inv p := by
    have hu := existsUnique_degree_eq hφ hφn hd
      ((orbitDegree_intCast_fst hφn hd p.val).trans (congrArg Int.cast p.property))
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq (hu.unique hu.exists.choose_spec p.property)))
  right_inv _ := rfl

variable {hφ : Injective φ} {hφn : φ.range = AddSubgroup.zmultiples (n : ℤ)}
  {hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩}

/-- A generator of degree `m` goes to its orbit. -/
@[simp]
theorem coe_degreeEquivOrbitDegree_apply {m : ℤ} (p : ({p | d p = m} : Set (Σ i, P i))) :
    (degreeEquivOrbitDegree hφ hφn hd m p : ι) = p.val.fst :=
  (rfl)

/-- The generator of degree `m` of an orbit lies in that orbit and has degree `m`. -/
theorem fst_degreeEquivOrbitDegree_symm_apply {m : ℤ}
    (i : {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = m}) :
    ((degreeEquivOrbitDegree hφ hφn hd m).symm i : Σ i, P i).fst = i.val :=
  (rfl)

/-- The cyclic matrix of a kernel of degree `1` on an orbit of degree `m` and an orbit of degree
`m + 1` is its coefficient on their generators of degrees `m` and `m + 1`. -/
theorem cyclicMatrix_eq_apply_degreeEquivOrbitDegree_symm {R : Type*} [AddCommMonoid R]
    {δ : (Σ i, P i) → (Σ i, P i) → R} (hδ : IsLaurentKernel d d 1 δ) {m : ℤ}
    (i : {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = m})
    (k : {k // orbitDegree (fun p ↦ (d p : ZMod n)) k = (m + 1 : ℤ)}) :
    cyclicMatrix δ i.val k.val = δ ((degreeEquivOrbitDegree hφ hφn hd m).symm i)
      ((degreeEquivOrbitDegree hφ hφn hd (m + 1)).symm k) := by
  set p := (degreeEquivOrbitDegree hφ hφn hd m).symm i
  set q := (degreeEquivOrbitDegree hφ hφn hd (m + 1)).symm k
  rw [cyclicMatrix_apply hδ.apply_vadd_vadd (show P i.val from (p : Σ i, P i).snd),
    orbitSum_apply]
  refine (finsum_eq_single _ (show P k.val from (q : Σ i, P i).snd) fun r hr ↦ ?_).trans rfl
  by_contra hne
  have hr' : d ⟨k.val, r⟩ = m + 1 := (hδ.degree_eq _ _ hne).trans (congrArg (· + 1) p.property)
  exact hr ((existsUnique_degree_eq hφ hφn hd k.property).unique hr' q.property)

/-- A sum over the generators of a function vanishing outside the degree `m` is the sum over the
orbits of degree `m` modulo `n` of its values at their generators of degree `m`. -/
theorem finsum_eq_sum_degreeEquivOrbitDegree_symm [Fintype ι] {M : Type*} [AddCommMonoid M]
    {m : ℤ} {f : (Σ i, P i) → M} (hf : support f ⊆ {p | d p = m}) :
    ∑ᶠ p, f p = ∑ i, f ((degreeEquivOrbitDegree hφ hφn hd m).symm i) := by
  rw [← finsum_eq_sum_of_fintype,
    finsum_comp_equiv (degreeEquivOrbitDegree hφ hφn hd m).symm (f := fun p ↦ f p),
    finsum_set_coe_eq_finsum_mem, finsum_mem_def, Set.indicator_eq_self.2 hf]

end Unfold

section UnfoldIso

universe u v

variable {R : Type u} [CommRing R] {H : Type*} [AddGroup H] {ι : Type v} [Fintype ι]
  {P : ι → Type v} [∀ i, AddTorsor H (P i)] {n : ℕ} {φ : H →+ ℤ} {d : (Σ i, P i) → ℤ}
  (hφ : Injective φ) (hφn : φ.range = AddSubgroup.zmultiples (n : ℤ))
  (hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩)
  {δ : (Σ i, P i) → (Σ i, P i) → R} (hδ : IsLaurentKernel d d 1 δ)
  (hδδ : ∀ p q, kernelComp δ δ p q = 0)

/-- The term of degree `m` of the finite Laurent complex is the term of degree `m` modulo `n` of
its cyclic specialization: the generator of degree `m` of an orbit goes to that orbit. -/
private def finsuppKernelComplexXEquivCyclic (m : ℤ) :
    (finsuppKernelComplex R d δ hδ.finite_support hδ.degree_eq hδδ).X m ≃ₗ[R]
      (cyclicComplex R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn hd) δ
        (hδ.intCast Int.cast_one) hδδ).X (m : ZMod n) :=
  finsuppKernelComplexXEquiv R d δ hδ.finite_support hδ.degree_eq hδδ m ≪≫ₗ
    Finsupp.supportedEquivFinsupp _ ≪≫ₗ
    Finsupp.domLCongr (degreeEquivOrbitDegree hφ hφn hd m) ≪≫ₗ
    Finsupp.linearEquivFunOnFinite R R _ ≪≫ₗ
    (cyclicComplexBasis R _ (intCast_apply_vadd hφn hd) δ (hδ.intCast Int.cast_one) hδδ
      (m : ZMod n)).equivFun.symm

/-- The coordinate of the image of `x` on the orbit `i` is the coefficient of `x` on the generator
of degree `m` of `i`. -/
private theorem cyclicComplexBasis_repr_finsuppKernelComplexXEquivCyclic (m : ℤ)
    (x : (finsuppKernelComplex R d δ hδ.finite_support hδ.degree_eq hδδ).X m)
    (i : {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = (m : ZMod n)}) :
    (cyclicComplexBasis R _ (intCast_apply_vadd hφn hd) δ (hδ.intCast Int.cast_one) hδδ
      (m : ZMod n)).repr (finsuppKernelComplexXEquivCyclic hφ hφn hd hδ hδδ m x) i =
      (finsuppKernelComplexXEquiv R d δ hδ.finite_support hδ.degree_eq hδδ m x : (Σ i, P i) →₀ R)
        ((degreeEquivOrbitDegree hφ hφn hd m).symm i) := by
  simp only [finsuppKernelComplexXEquivCyclic, LinearEquiv.trans_apply,
    Module.Basis.equivFun_symm_apply, Module.Basis.repr_sum_self,
    Finsupp.linearEquivFunOnFinite_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply,
    Finsupp.supportedEquivFinsupp_apply_apply]

/-- **The finite Laurent complex is the unfolding of its cyclic specialization.** Let translation
by a period `g` shift the integer degrees of the generators by `φ g`, for an injective
`φ : H →+ ℤ` with image `nℤ`, and let `δ` be a Laurent differential. Then the integer-graded
complex of finite combinations of `δ` is isomorphic to the unfolding along the integers of its
cyclic complex, graded modulo `n`: in degree `m` the generator of degree `m` of an orbit goes to
that orbit. -/
def finsuppKernelComplexIsoUnfold :
    finsuppKernelComplex R d δ hδ.finite_support hδ.degree_eq hδδ ≅
      (PeriodicComplex.unfoldFunctor (ModuleCat.{max u v} R) n).obj
        (cyclicComplex R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn hd) δ
          (hδ.intCast Int.cast_one) hδδ) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m ↦ (finsuppKernelComplexXEquivCyclic hφ hφn hd hδ hδδ m).toModuleIso)
    fun i j (hij : i + 1 = j) ↦ by
      subst hij
      ext x : 2
      rw [PeriodicComplex.unfoldFunctor_obj_d]
      refine (cyclicComplexBasis R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn hd) δ
        (hδ.intCast Int.cast_one) hδδ ((i + 1 : ℤ) : ZMod n)).repr.injective
        (Finsupp.ext fun k ↦ ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
      rw [cyclicComplexBasis_repr_finsuppKernelComplexXEquivCyclic,
        finsuppKernelComplexXEquiv_d rfl, finsuppKernelMap_apply,
        ← (cyclicComplexBasis R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn hd) δ
          (hδ.intCast Int.cast_one) hδδ (i : ZMod n)).sum_repr
          (finsuppKernelComplexXEquivCyclic hφ hφn hd hδ hδδ i x)]
      simp only [map_sum, map_smul]
      have hdj (j : {j // orbitDegree (fun p ↦ (d p : ZMod n)) j = (i : ZMod n)}) :
          (cyclicComplexBasis R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn hd) δ
            (hδ.intCast Int.cast_one) hδδ ((i + 1 : ℤ) : ZMod n)).repr
            (((cyclicComplex R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn hd) δ
              (hδ.intCast Int.cast_one) hδδ).d (i : ZMod n) ((i + 1 : ℤ) : ZMod n)).hom
              (cyclicComplexBasis R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn hd) δ
                (hδ.intCast Int.cast_one) hδδ (i : ZMod n) j)) k = cyclicMatrix δ j.val k.val := by
        rw [cyclicComplex_d_basis, map_sum, Finsupp.finsetSum_apply]
        simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k (fun c _ hc ↦ by rw [Finsupp.single_eq_of_ne' hc, mul_zero])
          (fun h ↦ (h (Finset.mem_univ k)).elim), Finsupp.single_eq_same, mul_one]
      rw [Finsupp.finsetSum_apply,
        finsum_eq_sum_degreeEquivOrbitDegree_symm (hφ := hφ) (hφn := hφn) (hd := hd) fun p hp ↦
        by_contra fun h ↦ hp (by
          rw [(Finsupp.mem_supported' _ _).1
            (finsuppKernelComplexXEquiv R d δ hδ.finite_support hδ.degree_eq hδδ i x).property p h,
            zero_mul])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.smul_apply, smul_eq_mul, cyclicComplexBasis_repr_finsuppKernelComplexXEquivCyclic,
        ← cyclicMatrix_eq_apply_degreeEquivOrbitDegree_symm hδ]
      exact congrArg (_ * ·) (hdj j)

/-- In degree `m`, the isomorphism with the unfolded cyclic complex sends a combination of
generators of degree `m` to the combination of their orbits: its coordinate on the orbit `i` is
the coefficient of the generator of degree `m` of `i`. -/
theorem cyclicComplexBasis_repr_finsuppKernelComplexIsoUnfold_hom_f (m : ℤ)
    (x : (finsuppKernelComplex R d δ hδ.finite_support hδ.degree_eq hδδ).X m)
    (i : {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = (m : ZMod n)}) :
    (cyclicComplexBasis R _ (intCast_apply_vadd hφn hd) δ (hδ.intCast Int.cast_one) hδδ
      (m : ZMod n)).repr (((finsuppKernelComplexIsoUnfold hφ hφn hd hδ hδδ).hom.f m).hom x) i =
      (finsuppKernelComplexXEquiv R d δ hδ.finite_support hδ.degree_eq hδδ m x : (Σ i, P i) →₀ R)
        ((degreeEquivOrbitDegree hφ hφn hd m).symm i) :=
  cyclicComplexBasis_repr_finsuppKernelComplexXEquivCyclic hφ hφn hd hδ hδδ m x i

/-- **The homology of the finite Laurent complex is cyclic homology.** Under the hypotheses of
`TauCeti.NovikovModule.finsuppKernelComplexIsoUnfold`, the homology of the finite Laurent complex
in degree `m` is the homology of its cyclic specialization in degree `m` modulo `n`. -/
def finsuppKernelComplexHomologyIso (m : ℤ) :
    (finsuppKernelComplex R d δ hδ.finite_support hδ.degree_eq hδδ).homology m ≅
      (cyclicComplex R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn hd) δ
        (hδ.intCast Int.cast_one) hδδ).homology (m : ZMod n) :=
  (HomologicalComplex.homologyFunctor _ _ m).mapIso
      (finsuppKernelComplexIsoUnfold hφ hφn hd hδ hδδ) ≪≫
    (PeriodicComplex.unfoldHomologyIso (ModuleCat.{max u v} R) n m).app _

end UnfoldIso

end NovikovModule

end TauCeti
