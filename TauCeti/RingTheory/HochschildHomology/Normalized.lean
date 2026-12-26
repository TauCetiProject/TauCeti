/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.Degenerate
public import TauCeti.RingTheory.HochschildHomology.Functoriality
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.LinearAlgebra.PiTensorProduct.Map
import TauCeti.LinearAlgebra.PiTensorProduct.Quotient

/-!
# Normalized Hochschild chains with coefficients in a bimodule

Let `A` be an algebra over a commutative ring `k` and `M` an `A`-bimodule. The **degenerate**
Hochschild `n`-chains are the span `Dₙ` in `M ⊗[k] A^{⊗n}` of the pure tensors
`m ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with some `aᵢ = 1`. They are the sum of the images of the degeneracies, and
the kernel of the map `M ⊗[k] A^{⊗n} → M ⊗[k] Ā^{⊗n}`, where `Ā = A / k·1`; no flatness is needed.
So the quotients are `M ⊗[k] Ā^{⊗n}`, and with the differential induced by the Hochschild boundary
they form the **normalized Hochschild chain complex**.

**The normalization theorem** says that the quotient map from the Hochschild chain complex to the
normalized one is a homotopy equivalence, for every commutative ring `k`. It is the statement for
simplicial modules in `TauCeti.AlgebraicTopology.DoldKan.Degenerate`, applied to the Hochschild
simplicial module. Hence the normalized complex computes `HHₙ(A, M)`, naturally in `A` and `M`.

The names here carry the qualifier `Bimodule` because `TauCeti.normalizedHochschildChains` is the
model for `M = A` that divides the tensor power `A^{⊗(n+1)}`; the two are compared in
`TauCeti.RingTheory.CyclicCohomology.Normalized.HochschildHomology`.

## Main definitions

* `TauCeti.degenerateBimoduleHochschildChains`: the degenerate `n`-chains.
* `TauCeti.normalizedBimoduleHochschildChains`: the normalized `n`-chains, their quotient.
* `TauCeti.normalizedBimoduleHochschildChainsEquiv`: the quotient by the degenerate chains is
  `M ⊗[k] Ā^{⊗n}`.
* `TauCeti.normalizedBimoduleHochschildChainsZeroEquiv`: in degree zero the quotient is `M`.
* `TauCeti.normalizedBimoduleHochschildChainComplex`: the normalized Hochschild chain complex.
* `TauCeti.normalizedBimoduleHochschildChainComplexπ`: the quotient map onto it.
* `TauCeti.homotopyEquivNormalizedBimoduleHochschildChainComplex`: the homotopy equivalence whose
  underlying map is the quotient map.
* `TauCeti.normalizedBimoduleHochschildChainComplexSection`: its homotopy inverse, a strict section
  of the quotient map.
* `TauCeti.hochschildHomologyNormalizedIso`: Hochschild homology is the homology of the normalized
  complex.
* `TauCeti.normalizedBimoduleHochschildChainComplexMap`: functoriality in `A` and `M`.

## Main results

* `TauCeti.degenerateBimoduleHochschildChains_le_iff`: a submodule contains the degenerate chains
  when it contains the pure tensors with an entry `1`.
* `TauCeti.degenerateChains_hochschildSimplicial`: the degenerate chains are those of the
  Hochschild simplicial module.
* `TauCeti.degenerateBimoduleHochschildChains_eq_ker`: they are the kernel of
  `M ⊗[k] A^{⊗n} → M ⊗[k] Ā^{⊗n}`.
* `TauCeti.degenerateBimoduleHochschildChains_succ_eq_top`: when every element of `A`
  is a scalar, every chain of positive degree is degenerate.
* `TauCeti.hochschildHomologyNormalizedIso_naturality`: naturality of the comparison of homology.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

section Degenerate

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]

/-- The **degenerate** Hochschild `n`-chains: the span of the pure tensors `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with
some `aᵢ = 1`. -/
def degenerateBimoduleHochschildChains (n : ℕ) : Submodule k (hochschildChains k A M n) :=
  Submodule.span k {t | ∃ (m : M) (a : Fin n → A) (i : Fin n), a i = 1 ∧ m ⊗ₜ tprod k a = t}

/-- The degenerate chains as a span of pure tensors. This unfolds
`TauCeti.degenerateBimoduleHochschildChains` outside the module where it is defined. -/
theorem degenerateBimoduleHochschildChains_def (n : ℕ) :
    degenerateBimoduleHochschildChains k A M n = Submodule.span k
      {t | ∃ (m : M) (a : Fin n → A) (i : Fin n), a i = 1 ∧ m ⊗ₜ tprod k a = t} :=
  (rfl)

/-- The **normalized** Hochschild `n`-chains with coefficients in `M`: the quotient of the chains
`M ⊗ A^{⊗n}` by the degenerate ones. For `M = A` the quotient of `A^{⊗(n+1)}` is
`TauCeti.normalizedHochschildChains`. -/
abbrev normalizedBimoduleHochschildChains (n : ℕ) : Type u :=
  hochschildChains k A M n ⧸ degenerateBimoduleHochschildChains k A M n

variable {k A M}

/-- Two linear maps out of the normalized chains that agree on the classes of the pure tensors
`m ⊗ a₁ ⊗ ⋯ ⊗ aₙ` are equal. -/
@[ext high]
theorem normalizedBimoduleHochschildChains_hom_ext {n : ℕ} {P : Type*} [AddCommGroup P]
    [Module k P] {f g : normalizedBimoduleHochschildChains k A M n →ₗ[k] P}
    (h : ∀ (m : M) (a : Fin n → A),
      f (Submodule.Quotient.mk (m ⊗ₜ tprod k a)) = g (Submodule.Quotient.mk (m ⊗ₜ tprod k a))) :
    f = g :=
  Submodule.linearMap_qext _ (hochschildChains_hom_ext h)

/-- A submodule contains the degenerate chains if and only if it contains the pure tensors with an
entry `1`. For the kernel of a linear map out of the chains this is the condition under which the
map descends to the normalized chains. -/
theorem degenerateBimoduleHochschildChains_le_iff {n : ℕ}
    {p : Submodule k (hochschildChains k A M n)} :
    degenerateBimoduleHochschildChains k A M n ≤ p ↔
      ∀ (m : M) (a : Fin n → A) (i : Fin n), a i = 1 → m ⊗ₜ tprod k a ∈ p := by
  rw [degenerateBimoduleHochschildChains_def, Submodule.span_le]
  exact ⟨fun h m a i ha ↦ h ⟨m, a, i, ha, rfl⟩, fun h _ ⟨m, a, i, ha, ht⟩ ↦ ht ▸ h m a i ha⟩

/-- A pure tensor with an entry `1` is degenerate. -/
theorem tmul_tprod_mem_degenerateBimoduleHochschildChains {n : ℕ} (m : M) {a : Fin n → A}
    {i : Fin n} (h : a i = 1) : m ⊗ₜ tprod k a ∈ degenerateBimoduleHochschildChains k A M n :=
  degenerateBimoduleHochschildChains_le_iff.1 le_rfl m a i h

/-- **A pure tensor one of whose entries is a scalar is degenerate.** -/
theorem tmul_tprod_mem_degenerateBimoduleHochschildChains_of_eq_algebraMap {n : ℕ} (m : M)
    {a : Fin n → A} {i : Fin n} {r : k} (h : a i = algebraMap k A r) :
    m ⊗ₜ tprod k a ∈ degenerateBimoduleHochschildChains k A M n := by
  have ha : a = Function.update a i (r • 1) := by
    rw [eq_comm, Function.update_eq_self_iff, h, Algebra.algebraMap_eq_smul_one]
  rw [ha, MultilinearMap.map_update_smul, TensorProduct.tmul_smul]
  exact Submodule.smul_mem _ _
    (tmul_tprod_mem_degenerateBimoduleHochschildChains m (Function.update_self i 1 a))

variable (k A M) in
/-- There are no nonzero degenerate chains of degree zero. -/
@[simp]
theorem degenerateBimoduleHochschildChains_zero :
    degenerateBimoduleHochschildChains k A M 0 = ⊥ := by
  simp [degenerateBimoduleHochschildChains_def]

variable (k A M) in
/-- **The normalized chains of degree zero are the coefficients**: there are no degenerate chains
of degree zero, and `C₀(A, M) = M`. -/
def normalizedBimoduleHochschildChainsZeroEquiv :
    normalizedBimoduleHochschildChains k A M 0 ≃ₗ[k] M :=
  Submodule.quotEquivOfEqBot _ (degenerateBimoduleHochschildChains_zero k A M) ≪≫ₗ
    hochschildChainsZeroEquiv k A M

/-- The identification of the normalized chains of degree zero with `M`, on the class of a
chain. -/
@[simp]
theorem normalizedBimoduleHochschildChainsZeroEquiv_mk (x : hochschildChains k A M 0) :
    normalizedBimoduleHochschildChainsZeroEquiv k A M (Submodule.Quotient.mk x) =
      hochschildChainsZeroEquiv k A M x := by
  rw [normalizedBimoduleHochschildChainsZeroEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEqBot_apply_mk]

/-- The inverse of the identification of the normalized chains of degree zero with `M`. -/
@[simp]
theorem normalizedBimoduleHochschildChainsZeroEquiv_symm_apply (m : M) :
    (normalizedBimoduleHochschildChainsZeroEquiv k A M).symm m =
      Submodule.Quotient.mk (m ⊗ₜ tprod k (isEmptyElim : Fin 0 → A)) := by
  rw [LinearEquiv.symm_apply_eq, normalizedBimoduleHochschildChainsZeroEquiv_mk,
    hochschildChainsZeroEquiv_tmul_tprod]

variable (k A M) in
/-- In positive degree the degenerate chains are the sum of the images of the degeneracies. -/
theorem degenerateBimoduleHochschildChains_succ (n : ℕ) :
    degenerateBimoduleHochschildChains k A M (n + 1) =
      ⨆ i : Fin (n + 1), LinearMap.range (hochschildChainDegeneracy k A M n i) := by
  refine le_antisymm (degenerateBimoduleHochschildChains_le_iff.2 fun m a i h ↦ ?_)
    (iSup_le fun i ↦ ?_)
  · refine Submodule.mem_iSup_of_mem i ⟨m ⊗ₜ tprod k (i.removeNth a), ?_⟩
    rw [hochschildChainDegeneracy_tmul_tprod, ← h, Fin.insertNth_self_removeNth]
  · rw [LinearMap.range_le_iff_comap,
      ← Submodule.ker_mkQ (degenerateBimoduleHochschildChains k A M (n + 1)),
      ← LinearMap.ker_comp, LinearMap.ker_eq_top]
    refine hochschildChains_hom_ext fun m a ↦ ?_
    rw [LinearMap.comp_apply, hochschildChainDegeneracy_tmul_tprod]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (tmul_tprod_mem_degenerateBimoduleHochschildChains m (Fin.insertNth_apply_same i _ _))

/-- When every element of `A` is a scalar, as for `A = k`, every chain of positive degree is
degenerate. -/
theorem degenerateBimoduleHochschildChains_succ_eq_top (h : Function.Surjective (algebraMap k A))
    (n : ℕ) : degenerateBimoduleHochschildChains k A M (n + 1) = ⊤ := by
  rw [← Submodule.ker_mkQ (degenerateBimoduleHochschildChains k A M (n + 1)), LinearMap.ker_eq_top]
  refine hochschildChains_hom_ext fun m a ↦ ?_
  obtain ⟨r, hr⟩ := h (a 0)
  exact (Submodule.Quotient.mk_eq_zero _).2
    (tmul_tprod_mem_degenerateBimoduleHochschildChains_of_eq_algebraMap m hr.symm)

/-- The maps of chains preserve the degenerate chains. -/
theorem hochschildChainsMap_mem_degenerateBimoduleHochschildChains {B N : Type u} [Ring B]
    [Algebra k B] [AddCommGroup N] [Module k N] (φ : A →ₐ[k] B) (f : M →ₗ[k] N) {n : ℕ}
    {x : hochschildChains k A M n} (hx : x ∈ degenerateBimoduleHochschildChains k A M n) :
    hochschildChainsMap φ f n x ∈ degenerateBimoduleHochschildChains k B N n := by
  refine degenerateBimoduleHochschildChains_le_iff (p :=
    (degenerateBimoduleHochschildChains k B N n).comap (hochschildChainsMap φ f n)) |>.2
      (fun m a i h ↦ ?_) hx
  rw [Submodule.mem_comap, hochschildChainsMap_tmul_tprod]
  exact tmul_tprod_mem_degenerateBimoduleHochschildChains (i := i) (f m) (by simp [h])

/-! ### Tensor coordinates -/

variable (k A M) in
/-- The map `M ⊗ A^{⊗n} → M ⊗ Ā^{⊗n}`, with `Ā = A / k·1`. -/
def hochschildChainsToNormalizedTensor (n : ℕ) :
    hochschildChains k A M n →ₗ[k] M ⊗[k] ⨂[k]^n (A ⧸ Submodule.span k {(1 : A)}) :=
  LinearMap.lTensor M (PiTensorProduct.map fun _ ↦ (Submodule.span k {(1 : A)}).mkQ)

/-- On pure tensors, the map to `M ⊗ Ā^{⊗n}` takes the class of every entry. -/
@[simp]
theorem hochschildChainsToNormalizedTensor_tmul_tprod {n : ℕ} (m : M) (a : Fin n → A) :
    hochschildChainsToNormalizedTensor k A M n (m ⊗ₜ tprod k a) =
      m ⊗ₜ tprod k fun i ↦ Submodule.Quotient.mk (a i) := by
  simp [hochschildChainsToNormalizedTensor]

variable (k A M) in
/-- Every element of `M ⊗ Ā^{⊗n}` comes from a chain. -/
theorem hochschildChainsToNormalizedTensor_surjective (n : ℕ) :
    Function.Surjective (hochschildChainsToNormalizedTensor k A M n) :=
  LinearMap.lTensor_surjective M <| TauCeti.PiTensorProduct.map_surjective fun _ ↦
    Submodule.mkQ_surjective _

variable (k A M) in
/-- **The degenerate chains are the kernel of `M ⊗ A^{⊗n} → M ⊗ Ā^{⊗n}`.** -/
theorem degenerateBimoduleHochschildChains_eq_ker (n : ℕ) :
    degenerateBimoduleHochschildChains k A M n =
      LinearMap.ker (hochschildChainsToNormalizedTensor k A M n) := by
  rw [hochschildChainsToNormalizedTensor,
    TauCeti.PiTensorProduct.ker_lTensor_map_mkQ_span M fun _ : Fin n ↦ {(1 : A)}]
  simp only [degenerateBimoduleHochschildChains_def, Set.mem_singleton_iff]

variable (k A M) in
/-- **Normalized Hochschild chains are `M ⊗ Ā^{⊗n}`**, with `Ā = A / k·1`. -/
def normalizedBimoduleHochschildChainsEquiv (n : ℕ) :
    normalizedBimoduleHochschildChains k A M n ≃ₗ[k]
      M ⊗[k] ⨂[k]^n (A ⧸ Submodule.span k {(1 : A)}) :=
  Submodule.quotEquivOfEq _ _ (degenerateBimoduleHochschildChains_eq_ker k A M n) ≪≫ₗ
    (hochschildChainsToNormalizedTensor k A M n).quotKerEquivOfSurjective
      (hochschildChainsToNormalizedTensor_surjective k A M n)

/-- The identification with `M ⊗ Ā^{⊗n}` on the class of a chain. -/
@[simp]
theorem normalizedBimoduleHochschildChainsEquiv_mk {n : ℕ} (x : hochschildChains k A M n) :
    normalizedBimoduleHochschildChainsEquiv k A M n (Submodule.Quotient.mk x) =
      hochschildChainsToNormalizedTensor k A M n x := by
  rw [normalizedBimoduleHochschildChainsEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The inverse of the identification with `M ⊗ Ā^{⊗n}` on pure tensors. -/
@[simp]
theorem normalizedBimoduleHochschildChainsEquiv_symm_tmul_tprod {n : ℕ} (m : M) (a : Fin n → A) :
    (normalizedBimoduleHochschildChainsEquiv k A M n).symm
        (m ⊗ₜ tprod k fun i ↦ Submodule.Quotient.mk (a i)) =
      Submodule.Quotient.mk (m ⊗ₜ tprod k a) := by
  rw [LinearEquiv.symm_apply_eq, normalizedBimoduleHochschildChainsEquiv_mk,
    hochschildChainsToNormalizedTensor_tmul_tprod]

end Degenerate

/-! ### The normalized complex -/

section Complex

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- The degenerate Hochschild chains are the degenerate chains of the Hochschild simplicial
module. -/
theorem degenerateChains_hochschildSimplicial (n : ℕ) :
    (hochschildSimplicial k A M).degenerateChains n =
      degenerateBimoduleHochschildChains k A M n := by
  cases n with
  | zero =>
    exact (hochschildSimplicial k A M).degenerateChains_zero.trans
      (degenerateBimoduleHochschildChains_zero k A M).symm
  | succ n =>
    refine Eq.trans ?_ (degenerateBimoduleHochschildChains_succ k A M n).symm
    refine (SimplicialObject.degenerateChains_succ _ n).trans (iSup_congr fun i ↦ ?_)
    exact congrArg (fun f ↦ LinearMap.range (ModuleCat.Hom.hom f)) (hochschildSimplicial_σ k A M i)

variable {k A M} in
/-- The Hochschild boundary of a degenerate chain is degenerate. -/
theorem hochschildBoundary_mem_degenerateBimoduleHochschildChains {n : ℕ}
    {x : hochschildChains k A M (n + 1)}
    (hx : x ∈ degenerateBimoduleHochschildChains k A M (n + 1)) :
    hochschildBoundary k A M n x ∈ degenerateBimoduleHochschildChains k A M n := by
  rw [← degenerateChains_hochschildSimplicial] at hx ⊢
  -- The chain `x` is an element of the simplicial module by `hochschildSimplicial_obj`, and of the
  -- term of degree `n + 1` of the complex by `hochschildChainComplex_X`.
  have h := (hochschildSimplicial k A M).d_mem_degenerateChains hx
  exact (congrArg (· ∈ _) (ConcreteCategory.congr_hom (hochschildChainComplex_d k A M n) x)).mp h

/-- The boundary of normalized chains, induced by the Hochschild boundary. -/
def normalizedBimoduleHochschildBoundary (n : ℕ) :
    normalizedBimoduleHochschildChains k A M (n + 1) →ₗ[k]
      normalizedBimoduleHochschildChains k A M n :=
  Submodule.mapQ _ _ (hochschildBoundary k A M n)
    fun _ ↦ hochschildBoundary_mem_degenerateBimoduleHochschildChains

variable {k A M} in
/-- The boundary of the class of a chain is the class of its Hochschild boundary. -/
@[simp]
theorem normalizedBimoduleHochschildBoundary_mk {n : ℕ} (x : hochschildChains k A M (n + 1)) :
    normalizedBimoduleHochschildBoundary k A M n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (hochschildBoundary k A M n x) :=
  (rfl)

/-- The **normalized Hochschild chain complex**: the quotient of the Hochschild chain complex by
the degenerate chains. -/
def normalizedBimoduleHochschildChainComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  (hochschildSimplicial k A M).normalizedQuotientComplex

/-- The term of degree `n` of the normalized Hochschild chain complex is the quotient of the
`n`-chains by the degenerate ones. -/
def normalizedBimoduleHochschildChainComplexXIso (n : ℕ) :
    (normalizedBimoduleHochschildChainComplex k A M).X n ≅
      ModuleCat.of k (normalizedBimoduleHochschildChains k A M n) :=
  (hochschildSimplicial k A M).normalizedQuotientComplexXIso n ≪≫
    (Submodule.quotEquivOfEq (M := hochschildChains k A M n) _ _
      (degenerateChains_hochschildSimplicial k A M n)).toModuleIso

/-- The quotient map from the Hochschild chain complex to the normalized one. -/
def normalizedBimoduleHochschildChainComplexπ :
    hochschildChainComplex k A M ⟶ normalizedBimoduleHochschildChainComplex k A M :=
  (hochschildSimplicial k A M).normalizedQuotientComplexπ

/-- In each degree the quotient map is the quotient map of modules. -/
@[reassoc]
theorem normalizedBimoduleHochschildChainComplexπ_f_comp_XIso_hom (n : ℕ) :
    (normalizedBimoduleHochschildChainComplexπ k A M).f n ≫
        (normalizedBimoduleHochschildChainComplexXIso k A M n).hom =
      ModuleCat.ofHom (degenerateBimoduleHochschildChains k A M n).mkQ := by
  -- By definition, the map and the identification of terms are those of the Hochschild simplicial
  -- module, the latter followed by the equality of the two submodules of degenerate chains.
  refine ((hochschildSimplicial k A M).normalizedQuotientComplexπ_f_comp_XIso_hom_assoc
    n _).trans ?_
  -- The chains `x` are elements of the simplicial module by `hochschildSimplicial_obj`.
  exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Submodule.quotEquivOfEq_mk
    (M := hochschildChains k A M n) _ _ (degenerateChains_hochschildSimplicial k A M n) x

/-- In each degree the quotient map sends a chain to its class. -/
@[simp]
theorem normalizedBimoduleHochschildChainComplexπ_f_apply {n : ℕ} (x : hochschildChains k A M n) :
    (normalizedBimoduleHochschildChainComplexXIso k A M n).hom
        ((normalizedBimoduleHochschildChainComplexπ k A M).f n x) = Submodule.Quotient.mk x := by
  have h (y : (hochschildChainComplex k A M).X n) :
      (normalizedBimoduleHochschildChainComplexXIso k A M n).hom
          ((normalizedBimoduleHochschildChainComplexπ k A M).f n y) =
        ModuleCat.ofHom (degenerateBimoduleHochschildChains k A M n).mkQ y := by
    rw [← CategoryTheory.comp_apply]
    exact ConcreteCategory.congr_hom
      (normalizedBimoduleHochschildChainComplexπ_f_comp_XIso_hom k A M n) y
  -- `x` is an element of the term of degree `n` of the complex by `hochschildChainComplex_X`.
  exact (h x).trans (Submodule.mkQ_apply _ x)

/-- The quotient map onto the normalized complex is surjective in each degree. -/
theorem normalizedBimoduleHochschildChainComplexπ_f_surjective (n : ℕ) :
    Function.Surjective ((normalizedBimoduleHochschildChainComplexπ k A M).f n) :=
  (hochschildSimplicial k A M).normalizedQuotientComplexπ_f_surjective n

/-- In each degree the quotient map onto the normalized complex is an epimorphism. -/
instance epi_normalizedBimoduleHochschildChainComplexπ_f (n : ℕ) :
    Epi ((normalizedBimoduleHochschildChainComplexπ k A M).f n) :=
  (hochschildSimplicial k A M).epi_normalizedQuotientComplexπ_f n

/-- The quotient map onto the normalized complex is an epimorphism. -/
instance epi_normalizedBimoduleHochschildChainComplexπ :
    Epi (normalizedBimoduleHochschildChainComplexπ k A M) :=
  (hochschildSimplicial k A M).epi_normalizedQuotientComplexπ

/-- Under the identifications of the terms, the differential of the normalized complex is induced
by the Hochschild boundary. -/
@[reassoc, elementwise]
theorem normalizedBimoduleHochschildChainComplex_d (n : ℕ) :
    (normalizedBimoduleHochschildChainComplex k A M).d (n + 1) n ≫
        (normalizedBimoduleHochschildChainComplexXIso k A M n).hom =
      (normalizedBimoduleHochschildChainComplexXIso k A M (n + 1)).hom ≫
        ModuleCat.ofHom (normalizedBimoduleHochschildBoundary k A M n) := by
  rw [← cancel_epi ((normalizedBimoduleHochschildChainComplexπ k A M).f (n + 1)),
    (normalizedBimoduleHochschildChainComplexπ k A M).comm_assoc,
    normalizedBimoduleHochschildChainComplexπ_f_comp_XIso_hom,
    normalizedBimoduleHochschildChainComplexπ_f_comp_XIso_hom_assoc, hochschildChainComplex_d]
  -- `x` is an element of the term of degree `n + 1` of the complex by `hochschildChainComplex_X`.
  exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (normalizedBimoduleHochschildBoundary_mk x).symm

/-- **The normalization theorem for Hochschild chains**: the quotient map onto the normalized
complex is a homotopy equivalence, for every commutative ring `k`, algebra `A` and bimodule
`M`. -/
def homotopyEquivNormalizedBimoduleHochschildChainComplex :
    HomotopyEquiv (hochschildChainComplex k A M) (normalizedBimoduleHochschildChainComplex k A M) :=
  (hochschildSimplicial k A M).homotopyEquivNormalizedQuotientComplex

/-- The homotopy equivalence of the normalization theorem is the quotient map. -/
@[simp]
theorem homotopyEquivNormalizedBimoduleHochschildChainComplex_hom :
    (homotopyEquivNormalizedBimoduleHochschildChainComplex k A M).hom =
      normalizedBimoduleHochschildChainComplexπ k A M :=
  (hochschildSimplicial k A M).homotopyEquivNormalizedQuotientComplex_hom

/-- The homotopy inverse of the quotient map onto the normalized Hochschild chain complex: the
idempotent `PInfty` of the Dold–Kan correspondence, descended to the quotient by the degenerate
chains. -/
def normalizedBimoduleHochschildChainComplexSection :
    normalizedBimoduleHochschildChainComplex k A M ⟶ hochschildChainComplex k A M :=
  (hochschildSimplicial k A M).normalizedQuotientComplexSection

/-- The homotopy inverse in the normalization theorem is
`TauCeti.normalizedBimoduleHochschildChainComplexSection`. -/
@[simp]
theorem homotopyEquivNormalizedBimoduleHochschildChainComplex_inv :
    (homotopyEquivNormalizedBimoduleHochschildChainComplex k A M).inv =
      normalizedBimoduleHochschildChainComplexSection k A M :=
  (hochschildSimplicial k A M).homotopyEquivNormalizedQuotientComplex_inv

/-- The quotient map followed by its homotopy inverse is the idempotent `PInfty` of the Hochschild
simplicial module. -/
@[reassoc (attr := simp)]
theorem normalizedBimoduleHochschildChainComplexπ_comp_section :
    normalizedBimoduleHochschildChainComplexπ k A M ≫
        normalizedBimoduleHochschildChainComplexSection k A M =
      AlgebraicTopology.DoldKan.PInfty (X := hochschildSimplicial k A M) :=
  (hochschildSimplicial k A M).normalizedQuotientComplexπ_comp_section

/-- The homotopy inverse of the quotient map is a strict section of it. -/
@[reassoc (attr := simp)]
theorem normalizedBimoduleHochschildChainComplexSection_comp_π :
    normalizedBimoduleHochschildChainComplexSection k A M ≫
        normalizedBimoduleHochschildChainComplexπ k A M =
      𝟙 (normalizedBimoduleHochschildChainComplex k A M) :=
  (hochschildSimplicial k A M).normalizedQuotientComplexSection_comp_π

/-- The quotient map onto the normalized complex is a quasi-isomorphism. -/
instance quasiIso_normalizedBimoduleHochschildChainComplexπ :
    QuasiIso (normalizedBimoduleHochschildChainComplexπ k A M) :=
  (hochschildSimplicial k A M).quasiIso_normalizedQuotientComplexπ

/-- **Hochschild homology is the homology of the normalized complex.** -/
def hochschildHomologyNormalizedIso (n : ℕ) :
    hochschildHomology k A M n ≅ (normalizedBimoduleHochschildChainComplex k A M).homology n :=
  (homotopyEquivNormalizedBimoduleHochschildChainComplex k A M).toHomologyIso n

/-- The identification of homology is induced by the quotient map. -/
@[simp]
theorem hochschildHomologyNormalizedIso_hom (n : ℕ) :
    (hochschildHomologyNormalizedIso k A M n).hom =
      HomologicalComplex.homologyMap (normalizedBimoduleHochschildChainComplexπ k A M) n := by
  rw [hochschildHomologyNormalizedIso, HomotopyEquiv.toHomologyIso_hom,
    homotopyEquivNormalizedBimoduleHochschildChainComplex_hom]

/-- The inverse of the identification of homology is induced by the section of the quotient map. -/
@[simp]
theorem hochschildHomologyNormalizedIso_inv (n : ℕ) :
    (hochschildHomologyNormalizedIso k A M n).inv =
      HomologicalComplex.homologyMap (normalizedBimoduleHochschildChainComplexSection k A M) n := by
  rw [hochschildHomologyNormalizedIso, HomotopyEquiv.toHomologyIso_inv,
    homotopyEquivNormalizedBimoduleHochschildChainComplex_inv]

end Complex

/-! ### Functoriality -/

section Functoriality

variable {k A B M N : Type u} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower k B N]
  [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]

/-- The map of normalized Hochschild chain complexes induced by an algebra homomorphism `φ` and a
linear map `f` of the coefficients intertwining the actions through `φ`. -/
def normalizedBimoduleHochschildChainComplexMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    normalizedBimoduleHochschildChainComplex k A M ⟶
      normalizedBimoduleHochschildChainComplex k B N :=
  SimplicialObject.normalizedQuotientComplexMap (hochschildSimplicialMap φ f hl hr)

/-- The quotient map onto the normalized complex is natural in the algebra and the bimodule. -/
@[reassoc]
theorem normalizedBimoduleHochschildChainComplexπ_naturality (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    hochschildChainComplexMap φ f hl hr ≫ normalizedBimoduleHochschildChainComplexπ k B N =
      normalizedBimoduleHochschildChainComplexπ k A M ≫
        normalizedBimoduleHochschildChainComplexMap φ f hl hr := by
  rw [hochschildChainComplexMap_def]
  exact SimplicialObject.normalizedQuotientComplexπ_naturality _

/-- In each degree the map of normalized complexes is the map induced on the quotients by the map
of chains. -/
@[reassoc]
theorem normalizedBimoduleHochschildChainComplexMap_f_comp_XIso_hom (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ) :
    (normalizedBimoduleHochschildChainComplexMap φ f hl hr).f n ≫
        (normalizedBimoduleHochschildChainComplexXIso k B N n).hom =
      (normalizedBimoduleHochschildChainComplexXIso k A M n).hom ≫
        ModuleCat.ofHom (Submodule.mapQ _ _ (hochschildChainsMap φ f n)
          fun _ ↦ hochschildChainsMap_mem_degenerateBimoduleHochschildChains φ f) := by
  rw [← cancel_epi ((normalizedBimoduleHochschildChainComplexπ k A M).f n),
    ← HomologicalComplex.comp_f_assoc, ← normalizedBimoduleHochschildChainComplexπ_naturality,
    HomologicalComplex.comp_f_assoc, normalizedBimoduleHochschildChainComplexπ_f_comp_XIso_hom,
    normalizedBimoduleHochschildChainComplexπ_f_comp_XIso_hom_assoc]
  -- `x` is an element of the term of degree `n` of the complex by `hochschildChainComplex_X`, and
  -- both sides send it to a class: the right one to that of `hochschildChainsMap φ f n x` by
  -- `Submodule.mapQ_apply`, which holds by definition.
  refine ModuleCat.hom_ext <| LinearMap.ext fun (x : hochschildChains k A M n) ↦ ?_
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (hochschildChainComplexMap_f_hom φ f hl hr n) x)

/-- On the classes of chains, the map of normalized complexes is induced by the map of chains. -/
@[simp]
theorem normalizedBimoduleHochschildChainComplexMap_f_apply (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) {n : ℕ}
    (y : (normalizedBimoduleHochschildChainComplex k A M).X n) :
    (normalizedBimoduleHochschildChainComplexXIso k B N n).hom
        ((normalizedBimoduleHochschildChainComplexMap φ f hl hr).f n y) =
      Submodule.mapQ _ _ (hochschildChainsMap φ f n)
        (fun _ ↦ hochschildChainsMap_mem_degenerateBimoduleHochschildChains φ f)
        ((normalizedBimoduleHochschildChainComplexXIso k A M n).hom y) :=
  ConcreteCategory.congr_hom
    (normalizedBimoduleHochschildChainComplexMap_f_comp_XIso_hom φ f hl hr n) y

/-- The identities induce the identity of the normalized complex. The intertwining hypotheses are
arguments, so that any proof of them can be used. -/
@[simp]
theorem normalizedBimoduleHochschildChainComplexMap_id
    (hl : ∀ (a : A) (m : M), (LinearMap.id : M →ₗ[k] M) (a • m) = AlgHom.id k A a • m)
    (hr : ∀ (a : A) (m : M), (LinearMap.id : M →ₗ[k] M) (op a • m) = op (AlgHom.id k A a) • m) :
    normalizedBimoduleHochschildChainComplexMap (AlgHom.id k A) LinearMap.id hl hr =
      𝟙 (normalizedBimoduleHochschildChainComplex k A M) := by
  rw [normalizedBimoduleHochschildChainComplexMap, hochschildSimplicialMap_id]
  exact SimplicialObject.normalizedQuotientComplexMap_id

/-- The maps of normalized complexes compose. The intertwining hypotheses `hl` and `hr` of the
composite are arguments, so that any proof of them can be used. -/
@[reassoc]
theorem normalizedBimoduleHochschildChainComplexMap_comp {C P : Type u} [Ring C] [Algebra k C]
    [AddCommGroup P] [Module k P] [Module C P] [Module Cᵐᵒᵖ P] [IsScalarTower k C P]
    [IsScalarTower k Cᵐᵒᵖ P] [SMulCommClass C Cᵐᵒᵖ P]
    (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) (g : N →ₗ[k] P) (f : M →ₗ[k] N)
    (hlg : ∀ (b : B) (n : N), g (b • n) = ψ b • g n)
    (hrg : ∀ (b : B) (n : N), g (op b • n) = op (ψ b) • g n)
    (hlf : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hrf : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (hl : ∀ (a : A) (m : M), (g ∘ₗ f) (a • m) = ψ.comp φ a • (g ∘ₗ f) m)
    (hr : ∀ (a : A) (m : M), (g ∘ₗ f) (op a • m) = op (ψ.comp φ a) • (g ∘ₗ f) m) :
    normalizedBimoduleHochschildChainComplexMap (ψ.comp φ) (g ∘ₗ f) hl hr =
      normalizedBimoduleHochschildChainComplexMap φ f hlf hrf ≫
        normalizedBimoduleHochschildChainComplexMap ψ g hlg hrg := by
  rw [normalizedBimoduleHochschildChainComplexMap,
    hochschildSimplicialMap_comp ψ φ g f hlg hrg hlf hrf hl hr]
  exact SimplicialObject.normalizedQuotientComplexMap_comp _ _

/-- The homotopy inverse of the quotient map is natural in the algebra and the bimodule. -/
@[reassoc]
theorem normalizedBimoduleHochschildChainComplexSection_naturality (φ : A →ₐ[k] B)
    (f : M →ₗ[k] N) (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    normalizedBimoduleHochschildChainComplexMap φ f hl hr ≫
        normalizedBimoduleHochschildChainComplexSection k B N =
      normalizedBimoduleHochschildChainComplexSection k A M ≫
        hochschildChainComplexMap φ f hl hr := by
  rw [hochschildChainComplexMap_def]
  exact SimplicialObject.normalizedQuotientComplexSection_naturality
    (hochschildSimplicialMap φ f hl hr)

/-- The identification of Hochschild homology with the homology of the normalized complex is
natural in the algebra and the bimodule. -/
theorem hochschildHomologyNormalizedIso_naturality (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ) :
    ModuleCat.ofHom (hochschildHomologyMap φ f hl hr n) ≫
        (hochschildHomologyNormalizedIso k B N n).hom =
      (hochschildHomologyNormalizedIso k A M n).hom ≫
        HomologicalComplex.homologyMap
          (normalizedBimoduleHochschildChainComplexMap φ f hl hr) n := by
  rw [hochschildHomologyMap_def, ModuleCat.ofHom_hom, hochschildHomologyNormalizedIso_hom,
    hochschildHomologyNormalizedIso_hom, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, normalizedBimoduleHochschildChainComplexπ_naturality]

end Functoriality

end TauCeti
