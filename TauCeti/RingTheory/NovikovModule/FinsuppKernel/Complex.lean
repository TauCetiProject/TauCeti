/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.RingTheory.NovikovModule.FinsuppKernel.Map

/-!
# The integer-graded complex of finite combinations of a kernel

A kernel `m : S₁ → S₀ → R` whose rows `m p` are finite combinations acts on finite combinations
of generators (`TauCeti.NovikovModule.finsuppKernelMap`), and composites of these maps are given by
composites of kernels (`TauCeti.NovikovModule.finsuppKernelMap_comp`). Grade the generators by
integer degrees `d : S → ℤ`. A kernel `δ` raising degrees by one with `δ ∘ δ = 0` as a composite
kernel then gives a cochain complex of `R`-modules, whose term of degree `n` is the module of
finite combinations of the generators of degree `n` (`TauCeti.NovikovModule.finsuppKernelComplex`).
Kernels of degree `0` commuting with the differentials give chain maps, and kernels of degree `-1`
give homotopies, so kernels inverse to each other up to kernel homotopies give a homotopy
equivalence (`TauCeti.NovikovModule.finsuppKernelComplexHomotopyEquiv`). No finiteness of the set of
generators is assumed.

For the Laurent kernels of the finite Laurent model, on generators `Σ i, P i` with each `P i` a
torsor under a group of periods, this is the *finite Laurent complex*, which is compared with its
cyclic specialization in `TauCeti.RingTheory.NovikovModule.Laurent.Complex`.

## Main definitions

* `TauCeti.NovikovModule.finsuppKernelComplex`: the integer-graded complex of finite combinations
  of a differential kernel.
* `TauCeti.NovikovModule.finsuppKernelComplexHom`,
  `TauCeti.NovikovModule.finsuppKernelComplexHomotopy`: the chain maps and homotopies given by
  kernels.
* `TauCeti.NovikovModule.finsuppKernelComplexHomotopyEquiv`: the homotopy equivalence given by
  kernels inverse to each other up to kernel homotopies.

## Main results

* `TauCeti.NovikovModule.finsuppKernelComplexHom_comp`: composition of chain maps is composition
  of kernels.
-/

public section

noncomputable section

open Function CategoryTheory

namespace TauCeti

namespace NovikovModule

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
  {S₂ : Type v} {d₂ : S₂ → ℤ} {δ₂ : S₂ → S₂ → R} {hδ₂ : ∀ p, (support (δ₂ p)).Finite}
  {hδ₂d : ∀ p q, δ₂ p q ≠ 0 → d₂ q = d₂ p + 1} {hδδ₂ : ∀ p q, kernelComp δ₂ δ₂ p q = 0}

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
@[simp]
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

/-- In each degree, the homotopy of a kernel is the map of the kernel. -/
@[simp]
theorem finsuppKernelComplexXEquiv_finsuppKernelComplexHomotopy_hom {Φ Ψ : S₁ → S₀ → R}
    {hΦ : ∀ p, (support (Φ p)).Finite} {hΦd : ∀ p q, Φ p q ≠ 0 → d₀ q = d₁ p}
    {hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q}
    {hΨ : ∀ p, (support (Ψ p)).Finite} {hΨd : ∀ p q, Ψ p q ≠ 0 → d₀ q = d₁ p}
    {hΨδ : ∀ p q, kernelComp δ₁ Ψ p q = kernelComp Ψ δ₀ p q} {K : S₁ → S₀ → R}
    {hK : ∀ p, (support (K p)).Finite} {hKd : ∀ p q, K p q ≠ 0 → d₀ q = d₁ p - 1}
    {hΦΨ : ∀ p q, Φ p q - Ψ p q = kernelComp K δ₀ p q + kernelComp δ₁ K p q} (p q : ℤ)
    (hpq : p + -1 = q) (x : (finsuppKernelComplex R d₁ δ₁ hδ₁ hδ₁d hδδ₁).X p) :
    (finsuppKernelComplexXEquiv R d₀ δ₀ hδ₀ hδ₀d hδδ₀ q
      (((finsuppKernelComplexHomotopy (hΦ := hΦ) (hΦd := hΦd) (hΦδ := hΦδ) (hΨ := hΨ)
        (hΨd := hΨd) (hΨδ := hΨδ) K hK hKd hΦΨ).hom p q).hom x) : S₀ →₀ R) =
      finsuppKernelMap K hK (finsuppKernelComplexXEquiv R d₁ δ₁ hδ₁ hδ₁d hδδ₁ p x) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHomotopy_hom_apply _ _ _ _ _ _ _ p q hpq x

/-- Composition of the chain maps of kernels is the chain map of the composite kernel. -/
theorem finsuppKernelComplexHom_comp {Φ : S₁ → S₀ → R} {hΦ : ∀ p, (support (Φ p)).Finite}
    {hΦd : ∀ p q, Φ p q ≠ 0 → d₀ q = d₁ p}
    {hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q} {Ψ : S₀ → S₂ → R}
    {hΨ : ∀ p, (support (Ψ p)).Finite} {hΨd : ∀ p q, Ψ p q ≠ 0 → d₂ q = d₀ p}
    {hΨδ : ∀ p q, kernelComp δ₀ Ψ p q = kernelComp Ψ δ₂ p q}
    (hΦΨd : ∀ p q, kernelComp Φ Ψ p q ≠ 0 → d₂ q = d₁ p)
    (hΦΨδ : ∀ p q, kernelComp δ₁ (kernelComp Φ Ψ) p q = kernelComp (kernelComp Φ Ψ) δ₂ p q) :
    finsuppKernelComplexHom (hδ₁ := hδ₁) (hδ₁d := hδ₁d) (hδδ₁ := hδδ₁) (hδ₀ := hδ₀)
        (hδ₀d := hδ₀d) (hδδ₀ := hδδ₀) Φ hΦ hΦd hΦδ ≫
      finsuppKernelComplexHom (hδ₀ := hδ₂) (hδ₀d := hδ₂d) (hδδ₀ := hδδ₂) Ψ hΨ hΨd hΨδ =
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
      (finite_support_diagonal fun _ ↦ 1) hd hδ =
      𝟙 (finsuppKernelComplex R d₁ δ₁ hδ₁ hδ₁d hδδ₁) := by
  unfold finsuppKernelComplexHom
  simp only [finsuppKernelMap_ite_eq]
  exact gradedCochainComplexHom_id

variable [DecidableEq S₁]

/-- The homotopy from the composite of the chain maps of kernels `Φ` and `Ψ` to the identity given
by a kernel homotopy `K` of degree `-1` between `Φ Ψ` and the identity kernel,
`Φ Ψ - 1 = K δ₁ + δ₁ K` as composite kernels. -/
private def finsuppKernelComplexHomCompHomotopyId {Φ : S₁ → S₀ → R} {Ψ : S₀ → S₁ → R}
    {hΦ : ∀ p, (support (Φ p)).Finite} {hΨ : ∀ p, (support (Ψ p)).Finite}
    {hΦd : ∀ p q, Φ p q ≠ 0 → d₀ q = d₁ p} {hΨd : ∀ p q, Ψ p q ≠ 0 → d₁ q = d₀ p}
    {hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q}
    {hΨδ : ∀ p q, kernelComp δ₀ Ψ p q = kernelComp Ψ δ₁ p q} (K : S₁ → S₁ → R)
    (hK : ∀ p, (support (K p)).Finite) (hKd : ∀ p q, K p q ≠ 0 → d₁ q = d₁ p - 1)
    (hΦΨ : ∀ p q, kernelComp Φ Ψ p q - (if p = q then 1 else 0) =
      kernelComp K δ₁ p q + kernelComp δ₁ K p q) :
    Homotopy (finsuppKernelComplexHom (hδ₁ := hδ₁) (hδ₁d := hδ₁d) (hδδ₁ := hδδ₁) (hδ₀ := hδ₀)
        (hδ₀d := hδ₀d) (hδδ₀ := hδδ₀) Φ hΦ hΦd hΦδ ≫ finsuppKernelComplexHom Ψ hΨ hΨd hΨδ)
      (𝟙 _) :=
  -- The composite kernel `Φ Ψ` commutes with `δ₁`, as `Φ` and `Ψ` commute with the differentials.
  have hΦΨδ : kernelComp δ₁ (kernelComp Φ Ψ) = kernelComp (kernelComp Φ Ψ) δ₁ := by
    rw [← kernelComp_assoc _ hδ₁ hΦ, funext₂ hΦδ, kernelComp_assoc _ hΦ hδ₀, funext₂ hΨδ,
      kernelComp_assoc _ hΦ hΨ]
  (Homotopy.ofEq (finsuppKernelComplexHom_comp (fun p q h ↦ by
      simpa using degree_eq_of_kernelComp_ne_zero (a := 0) (b := 0)
        (fun r hr ↦ (hΦd p r hr).trans (add_zero _).symm)
        (fun r hr ↦ (hΨd r q hr).trans (add_zero _).symm) h)
    (congrFun₂ hΦΨδ))).trans
    ((finsuppKernelComplexHomotopy
      (hΨd := fun p q h ↦ congrArg d₁ (by_contra fun hpq ↦ h (ite_eq_right hpq)).symm)
      (hΨδ := fun p q ↦ by rw [kernelComp_ite_eq, ite_eq_kernelComp]) K hK hKd hΦΨ).trans
      (Homotopy.ofEq finsuppKernelComplexHom_ite_eq))

variable [DecidableEq S₀]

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
  homotopyHomInvId := finsuppKernelComplexHomCompHomotopyId K hK hKd hΦΨ
  homotopyInvHomId := finsuppKernelComplexHomCompHomotopyId K' hK' hK'd hΨΦ

section HomotopyEquiv

variable {Φ : S₁ → S₀ → R} {Ψ : S₀ → S₁ → R} {K : S₁ → S₁ → R} {K' : S₀ → S₀ → R}
  {hΦ : ∀ p, (support (Φ p)).Finite} {hΨ : ∀ p, (support (Ψ p)).Finite}
  {hK : ∀ p, (support (K p)).Finite} {hK' : ∀ p, (support (K' p)).Finite}
  {hΦd : ∀ p q, Φ p q ≠ 0 → d₀ q = d₁ p} {hΨd : ∀ p q, Ψ p q ≠ 0 → d₁ q = d₀ p}
  {hKd : ∀ p q, K p q ≠ 0 → d₁ q = d₁ p - 1} {hK'd : ∀ p q, K' p q ≠ 0 → d₀ q = d₀ p - 1}
  {hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q}
  {hΨδ : ∀ p q, kernelComp δ₀ Ψ p q = kernelComp Ψ δ₁ p q}
  {hΦΨ : ∀ p q, kernelComp Φ Ψ p q - (if p = q then 1 else 0) =
    kernelComp K δ₁ p q + kernelComp δ₁ K p q}
  {hΨΦ : ∀ p q, kernelComp Ψ Φ p q - (if p = q then 1 else 0) =
    kernelComp K' δ₀ p q + kernelComp δ₀ K' p q}

/-- The forward map of the homotopy equivalence given by kernels is the chain map of `Φ`. -/
@[simp]
theorem finsuppKernelComplexHomotopyEquiv_hom :
    (finsuppKernelComplexHomotopyEquiv (hδ₁ := hδ₁) (hδ₁d := hδ₁d) (hδδ₁ := hδδ₁) (hδ₀ := hδ₀)
        (hδ₀d := hδ₀d) (hδδ₀ := hδδ₀) Φ Ψ K K' hΦ hΨ hK hK' hΦd hΨd hKd hK'd hΦδ hΨδ hΦΨ
        hΨΦ).hom =
      finsuppKernelComplexHom Φ hΦ hΦd hΦδ :=
  (rfl)

/-- The backward map of the homotopy equivalence given by kernels is the chain map of `Ψ`. -/
@[simp]
theorem finsuppKernelComplexHomotopyEquiv_inv :
    (finsuppKernelComplexHomotopyEquiv (hδ₁ := hδ₁) (hδ₁d := hδ₁d) (hδδ₁ := hδδ₁) (hδ₀ := hδ₀)
        (hδ₀d := hδ₀d) (hδδ₀ := hδδ₀) Φ Ψ K K' hΦ hΨ hK hK' hΦd hΨd hKd hK'd hΦδ hΨδ hΦΨ
        hΨΦ).inv =
      finsuppKernelComplexHom Ψ hΨ hΨd hΨδ :=
  (rfl)

end HomotopyEquiv

end Maps

end NovikovModule

end TauCeti
