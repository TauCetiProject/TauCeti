/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Finsupp.Supported
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Upper semicontinuity of fibre dimensions

For a module `M` over a commutative ring `R`, the fibre of `M` at a prime `p` is the
`κ(p)`-vector space `κ(p) ⊗[R] M`. This file proves that the dimensions of fibres, and of the
fibrewise homology of a complex, jump up only on closed subsets of `Spec R`.

* If `M` is finite, `p ↦ dim κ(p) ⊗[R] M` is upper semicontinuous: the primes where it exceeds
  `k` form the zero locus of the Fitting ideal `Fitt_k(M)`.
* If `M` is finite and `R → K`, `R → L` are homomorphisms to fields with
  `ker (R → K) ⊆ ker (R → L)`, then `dim_K (K ⊗[R] M) ≤ dim_L (L ⊗[R] M)`.
* If `M₁ → M₂ → M₃` is a complex with `M₂` finite and `M₃` projective, then the
  dimension of the homology of `κ(p) ⊗ M₁ → κ(p) ⊗ M₂ → κ(p) ⊗ M₃` is upper semicontinuous in `p`.

The last statement is the algebraic core of the semicontinuity theorem for the cohomology of
the fibres of a proper morphism: once that cohomology is computed by a bounded complex of finite
projective modules, upper semicontinuity of `s ↦ dim Hⁱ(X_s, F_s)` follows. At each prime, the
dimension of the fibre homology at `M₂` plus `dim κ(p) ⊗ M₃` equals the sum of the fibre
dimensions of `coker(M₁ → M₂)` and `coker(M₂ → M₃)`
(`LinearMap.finrank_fiber_homology_add_finrank_fiber`). The cokernels are finite modules, and
`dim κ(p) ⊗ M₃` is locally constant because `M₃` is finite projective. A projective `M₃` is
reduced to this case, since `g` factors through a finite free summand.

## Main declarations

* `LinearMap.finrank_fiber_homology_add_finrank_fiber`: at each prime, the dimension of the fibre
  homology plus `dim κ(p) ⊗ M₃` is the sum of the fibre dimensions of the two cokernels.
* `LinearMap.isLocallyConstant_finrank_fiber_quotient_range`: for a complex `M₁ → M₂ → M₃` with
  `M₂` finite and `M₃` finite projective, if the fibre homology has locally constant dimension
  then so do the fibres of both cokernels.
* `Module.upperSemicontinuous_finrank_fiber`: fibre dimensions of a finite module are upper
  semicontinuous on `Spec R`.
* `Module.finrank_tensorProduct_le_of_ker_le`: the fibre dimension of a finite module at a
  field-valued point does not drop under specialization.
* `LinearMap.upperSemicontinuous_finrank_fiber_homology`: dimensions of the fibrewise homology of
  a complex `M₁ → M₂ → M₃` with `M₂` finite and `M₃` projective are upper semicontinuous.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.8 and the proof of Theorem III.12.8.
* D. Mumford, *Abelian Varieties*, §5, Corollary (a).
-/

public section

open TensorProduct Module

namespace Module

variable {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- The dimension `dim κ(p) ⊗[R] M` of the fibres of a finite module `M` is an upper
semicontinuous function of `p ∈ Spec R`: the primes where it exceeds `k` form the zero locus of
the Fitting ideal `Fitt_k(M)`, a closed set. -/
theorem upperSemicontinuous_finrank_fiber [Module.Finite R M] :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) := by
  refine upperSemicontinuous_iff_isOpen_preimage.2 fun y ↦ ?_
  cases y with
  | zero => simp
  | succ k =>
    convert (PrimeSpectrum.isClosed_zeroLocus (TauCeti.fittingIdeal R M k : Set R)).isOpen_compl
    ext p
    simp [PrimeSpectrum.mem_zeroLocus]

/-- **The fibre dimension of a finite module does not drop under specialization.** If the kernel of
`R → K` is contained in the kernel of `R → L`, for fields `K` and `L`, then
`dim_K (K ⊗[R] M) ≤ dim_L (L ⊗[R] M)`. -/
theorem finrank_tensorProduct_le_of_ker_le [Module.Finite R M] {K L : Type*} [Field K] [Field L]
    [Algebra R K] [Algebra R L]
    (h : RingHom.ker (algebraMap R K) ≤ RingHom.ker (algebraMap R L)) :
    finrank K (K ⊗[R] M) ≤ finrank L (L ⊗[R] M) := by
  -- The Fitting ideal `Fitt_k(M)` lies in the kernel of a point exactly when the fibre there has
  -- dimension greater than `k`.
  refine le_of_forall_lt fun k hk ↦ ?_
  rw [← TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank, Ideal.map_eq_bot_iff_le_ker] at hk ⊢
  exact hk.trans h

end Module

namespace LinearMap

variable {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- For a complex `M₁ → M₂ → M₃` of `R`-modules with `M₂` and `M₃` finite, at every prime `p` the
dimension of the homology of `κ(p) ⊗ M₁ → κ(p) ⊗ M₂ → κ(p) ⊗ M₃`, plus `dim κ(p) ⊗ M₃`, is the sum
of the fibre dimensions of `M₂ ⧸ range f` and `M₃ ⧸ range g`. -/
theorem finrank_fiber_homology_add_finrank_fiber [Module.Finite R M₂] [Module.Finite R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hfg : g ∘ₗ f = 0) (p : PrimeSpectrum R) :
    finrank p.asIdeal.ResidueField
        ((ker (g.baseChange p.asIdeal.ResidueField)).map
          (range (f.baseChange p.asIdeal.ResidueField)).mkQ) +
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M₃) =
    finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (M₂ ⧸ range f)) +
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (M₃ ⧸ range g)) := by
  rw [(f.cokernelBaseChangeEquiv (S := p.asIdeal.ResidueField)).finrank_eq,
    (g.cokernelBaseChangeEquiv (S := p.asIdeal.ResidueField)).finrank_eq]
  exact finrank_map_mkQ_ker_add_finrank _ _ (by rw [← baseChange_comp, hfg, baseChange_zero])

/-- If the fibre homology of `M₁ → M₂ → M₃` has locally constant dimension, then so do the fibres
of both cokernels `M₂ ⧸ range f` and `M₃ ⧸ range g`, provided `M₂` is finite and `M₃` is finite
projective. -/
theorem isLocallyConstant_finrank_fiber_quotient_range [Module.Finite R M₂]
    [Module.Finite R M₃] [Module.Projective R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((ker (g.baseChange p.asIdeal.ResidueField)).map
        (range (f.baseChange p.asIdeal.ResidueField)).mkQ)) :
    (IsLocallyConstant fun p : PrimeSpectrum R ↦
        finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (M₂ ⧸ range f))) ∧
      IsLocallyConstant fun p : PrimeSpectrum R ↦
        finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (M₃ ⧸ range g)) := by
  have := Module.finitePresentation_of_projective R M₃
  -- The sum of the two cokernel dimensions is the fibre homology dimension plus the locally
  -- constant rank of `M₃`.
  have hsum : IsLocallyConstant fun p : PrimeSpectrum R ↦
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (M₂ ⧸ range f)) +
        finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (M₃ ⧸ range g)) := by
    convert h.add (isLocallyConstant_rankAtStalk (R := R) (M := M₃)) using 1
    funext p
    rw [Pi.add_apply, rankAtStalk_eq, finrank_fiber_homology_add_finrank_fiber f g hfg p]
  have hu := upperSemicontinuous_finrank_fiber (R := R) (M₂ ⧸ range f)
  have hv := upperSemicontinuous_finrank_fiber (R := R) (M₃ ⧸ range g)
  refine ⟨hu.isLocallyConstant_of_isLocallyConstant_add hv hsum,
    hv.isLocallyConstant_of_isLocallyConstant_add hu ?_⟩
  simpa only [add_comm] using hsum

/-- The case of `upperSemicontinuous_finrank_fiber_homology` with `M₃` finite projective. -/
private theorem upperSemicontinuous_finrank_fiber_homology_of_finite
    {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂] [Module.Finite R M₃]
    [Module.Projective R M₃] (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hfg : g ∘ₗ f = 0) :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦
      finrank p.asIdeal.ResidueField
        ((ker (g.baseChange p.asIdeal.ResidueField)).map
          (range (f.baseChange p.asIdeal.ResidueField)).mkQ) := by
  have := Module.finitePresentation_of_projective R M₃
  have key (q : PrimeSpectrum R) :
      finrank q.asIdeal.ResidueField
          ((ker (g.baseChange q.asIdeal.ResidueField)).map
            (range (f.baseChange q.asIdeal.ResidueField)).mkQ) + rankAtStalk M₃ q =
        finrank q.asIdeal.ResidueField (q.asIdeal.Fiber (M₂ ⧸ range f)) +
          finrank q.asIdeal.ResidueField (q.asIdeal.Fiber (M₃ ⧸ range g)) := by
    rw [rankAtStalk_eq]
    exact finrank_fiber_homology_add_finrank_fiber f g hfg q
  -- Near `p` the fibre dimension of `M₃` is constant and those of the two cokernels do not
  -- increase.
  intro p y hy
  filter_upwards [(isLocallyConstant_rankAtStalk (R := R) (M := M₃)).eventually_eq p,
    upperSemicontinuous_finrank_fiber (M₂ ⧸ range f) p _ (Nat.lt_succ_self _),
    upperSemicontinuous_finrank_fiber (M₃ ⧸ range g) p _ (Nat.lt_succ_self _)] with q hq hf hg
  have := key p
  have := key q
  dsimp only at hy hf hg
  omega

/-- For a complex `M₁ → M₂ → M₃` of `R`-modules with `M₂` finite and `M₃` projective, the
dimension of the homology of the fibre `κ(p) ⊗ M₁ → κ(p) ⊗ M₂ → κ(p) ⊗ M₃` is an upper
semicontinuous function of `p ∈ Spec R`. The homology is written as the image of the cycles
`ker (κ(p) ⊗ g)` in the cokernel of `κ(p) ⊗ f`. -/
theorem upperSemicontinuous_finrank_fiber_homology [Module.Finite R M₂]
    [Module.Projective R M₃] (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hfg : g ∘ₗ f = 0) :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦
      finrank p.asIdeal.ResidueField
        ((ker (g.baseChange p.asIdeal.ResidueField)).map
          (range (f.baseChange p.asIdeal.ResidueField)).mkQ) := by
  classical
  -- `M₃` is a retract of the free module `M₃ →₀ R`, and `g` takes values in a finite free summand
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := R) (P := M₃)).mp inferInstance
  obtain ⟨π, hπ⟩ : ∃ π : (M₃ →₀ R) →ₗ[R] M₃, π ∘ₗ s = .id := ⟨_, hs⟩
  obtain ⟨S, hS⟩ := (s ∘ₗ g).exists_finset_support_subset
  have hrange : ∀ x, s (g x) ∈ Finsupp.supported R R (S : Set M₃) := fun x ↦
    (Finsupp.mem_supported R _).mpr (hS x)
  let L := Finsupp.supported R R (S : Set M₃)
  have : Module.Finite R L :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := R) (R := R) (S : Set M₃)).symm
  have : Module.Projective R L :=
    Module.Projective.of_equiv (Finsupp.supportedEquivFinsupp (M := R) (R := R) (S : Set M₃)).symm
  let a : L →ₗ[R] M₃ := π ∘ₗ L.subtype
  let b : M₃ →ₗ[R] L := Finsupp.restrictDom R R (S : Set M₃) ∘ₗ s
  have hab : (a ∘ₗ b) ∘ₗ g = g := LinearMap.ext fun x ↦ by
    have : (Finsupp.restrictDom R R (S : Set M₃) (s (g x)) : M₃ →₀ R) = s (g x) :=
      congrArg Subtype.val (LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (S : Set M₃))
        ⟨s (g x), hrange x⟩)
    simp only [LinearMap.comp_apply, a, b, Submodule.subtype_apply, this]
    exact LinearMap.congr_fun hπ (g x)
  have hker (q : PrimeSpectrum R) : ker ((b ∘ₗ g).baseChange q.asIdeal.ResidueField) =
      ker (g.baseChange q.asIdeal.ResidueField) := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have h := congrArg (a.baseChange q.asIdeal.ResidueField)
        (LinearMap.mem_ker.mp hx)
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_assoc, hab] at h
      simpa using h
    · rw [LinearMap.mem_ker] at hx ⊢
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply, hx, map_zero]
  have := upperSemicontinuous_finrank_fiber_homology_of_finite (M₃ := L) f (b ∘ₗ g)
    (by rw [LinearMap.comp_assoc, hfg, LinearMap.comp_zero])
  convert this using 3 with q
  rw [hker q]

end LinearMap
