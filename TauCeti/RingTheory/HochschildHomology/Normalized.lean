/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.Degenerate
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains
public import TauCeti.RingTheory.HochschildHomology.Functoriality
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.Quotient
import TauCeti.RingTheory.CyclicCohomology.Normalized.TensorCoordinates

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

For `M = A`, moving the coefficient to the zeroth slot identifies the normalized complex with
`TauCeti.normalizedHochschildChains.chainComplex`, the complex underlying Connes' operator.

## Main definitions

* `TauCeti.hochschildDegenerateChains`: the degenerate `n`-chains.
* `TauCeti.hochschildNormalizedChainsEquiv`: the quotient by the degenerate chains is
  `M ⊗[k] Ā^{⊗n}`.
* `TauCeti.hochschildNormalizedChainComplex`: the normalized Hochschild chain complex.
* `TauCeti.hochschildNormalizedChainComplexπ`: the quotient map onto it.
* `TauCeti.homotopyEquivHochschildNormalizedChainComplex`: the homotopy equivalence whose
  underlying map is the quotient map.
* `TauCeti.hochschildHomologyNormalizedIso`: Hochschild homology is the homology of the normalized
  complex.
* `TauCeti.hochschildNormalizedChainComplexSelfIso`: for `M = A`, the comparison with
  `TauCeti.normalizedHochschildChains.chainComplex`.

## Main results

* `TauCeti.degenerateChains_hochschildSimplicial`: the degenerate chains are those of the
  Hochschild simplicial module.
* `TauCeti.hochschildDegenerateChains_eq_ker`: they are the kernel of
  `M ⊗[k] A^{⊗n} → M ⊗[k] Ā^{⊗n}`.
* `TauCeti.hochschildDegenerateChains_succ_eq_top`: when every element of `A` is a scalar, every
  chain of positive degree is degenerate.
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
def hochschildDegenerateChains (n : ℕ) : Submodule k (hochschildChains k A M n) :=
  Submodule.span k {t | ∃ (m : M) (a : Fin n → A) (i : Fin n), a i = 1 ∧ m ⊗ₜ tprod k a = t}

variable {k A M}

/-- A pure tensor with an entry `1` is degenerate. -/
theorem tmul_tprod_mem_hochschildDegenerateChains {n : ℕ} (m : M) {a : Fin n → A} {i : Fin n}
    (h : a i = 1) : m ⊗ₜ tprod k a ∈ hochschildDegenerateChains k A M n :=
  Submodule.subset_span ⟨m, a, i, h, rfl⟩

/-- **A pure tensor one of whose entries is a scalar is degenerate.** -/
theorem tmul_tprod_mem_hochschildDegenerateChains_of_eq_algebraMap {n : ℕ} (m : M)
    {a : Fin n → A} {i : Fin n} {r : k} (h : a i = algebraMap k A r) :
    m ⊗ₜ tprod k a ∈ hochschildDegenerateChains k A M n := by
  have ha : a = Function.update a i (r • 1) := by
    rw [eq_comm, Function.update_eq_self_iff, h, Algebra.algebraMap_eq_smul_one]
  rw [ha, MultilinearMap.map_update_smul, TensorProduct.tmul_smul]
  exact Submodule.smul_mem _ _
    (tmul_tprod_mem_hochschildDegenerateChains m (Function.update_self i 1 a))

variable (k A M) in
/-- There are no nonzero degenerate chains of degree zero. -/
@[simp]
theorem hochschildDegenerateChains_zero : hochschildDegenerateChains k A M 0 = ⊥ := by
  simp [hochschildDegenerateChains]

variable (k A M) in
/-- In positive degree the degenerate chains are the sum of the images of the degeneracies. -/
theorem hochschildDegenerateChains_succ (n : ℕ) :
    hochschildDegenerateChains k A M (n + 1) =
      ⨆ i : Fin (n + 1), LinearMap.range (hochschildChainDegeneracy k A M n i) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun i ↦ ?_)
  · rintro _ ⟨m, a, i, h, rfl⟩
    refine Submodule.mem_iSup_of_mem i ⟨m ⊗ₜ tprod k (i.removeNth a), ?_⟩
    rw [hochschildChainDegeneracy_tmul_tprod, ← h, Fin.insertNth_self_removeNth]
  · rw [LinearMap.range_le_iff_comap,
      ← Submodule.ker_mkQ (hochschildDegenerateChains k A M (n + 1)),
      ← LinearMap.ker_comp, LinearMap.ker_eq_top]
    refine hochschildChains_hom_ext fun m a ↦ ?_
    rw [LinearMap.comp_apply, hochschildChainDegeneracy_tmul_tprod]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (tmul_tprod_mem_hochschildDegenerateChains m (Fin.insertNth_apply_same i _ _))

/-- When every element of `A` is a scalar, as for `A = k`, every chain of positive degree is
degenerate. -/
theorem hochschildDegenerateChains_succ_eq_top (h : Function.Surjective (algebraMap k A)) (n : ℕ) :
    hochschildDegenerateChains k A M (n + 1) = ⊤ := by
  rw [← Submodule.ker_mkQ (hochschildDegenerateChains k A M (n + 1)), LinearMap.ker_eq_top]
  refine hochschildChains_hom_ext fun m a ↦ ?_
  obtain ⟨r, hr⟩ := h (a 0)
  exact (Submodule.Quotient.mk_eq_zero _).2
    (tmul_tprod_mem_hochschildDegenerateChains_of_eq_algebraMap m hr.symm)

/-! ### Tensor coordinates -/

variable (k A M) in
/-- The map `M ⊗ A^{⊗n} → M ⊗ Ā^{⊗n}`, with `Ā = A / k·1`. -/
def hochschildChainsToReduced (n : ℕ) :
    hochschildChains k A M n →ₗ[k] M ⊗[k] ⨂[k]^n (A ⧸ Submodule.span k {(1 : A)}) :=
  LinearMap.lTensor M (PiTensorProduct.map fun _ ↦ (Submodule.span k {(1 : A)}).mkQ)

/-- On pure tensors, the map to `M ⊗ Ā^{⊗n}` takes the class of every entry. -/
@[simp]
theorem hochschildChainsToReduced_tmul_tprod {n : ℕ} (m : M) (a : Fin n → A) :
    hochschildChainsToReduced k A M n (m ⊗ₜ tprod k a) =
      m ⊗ₜ tprod k fun i ↦ Submodule.Quotient.mk (a i) := by
  simp [hochschildChainsToReduced]

private theorem hochschildDegenerateChains_le_ker (n : ℕ) :
    hochschildDegenerateChains k A M n ≤ LinearMap.ker (hochschildChainsToReduced k A M n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, a, i, h, rfl⟩
  have hi : (Submodule.Quotient.mk (a i) : A ⧸ Submodule.span k {(1 : A)}) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (h ▸ Submodule.mem_span_singleton_self _)
  rw [SetLike.mem_coe, LinearMap.mem_ker, hochschildChainsToReduced_tmul_tprod,
    (tprod k).map_coord_zero i hi, TensorProduct.tmul_zero]

/-- The class of `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ` modulo degenerate chains, multilinear in the `aᵢ`, with values
in linear maps of `m`. -/
private def classTensor (n : ℕ) : (Fin n → A) →ₘₗ[k]
    (M →ₗ[k] hochschildChains k A M n ⧸ hochschildDegenerateChains k A M n) :=
  (((hochschildDegenerateChains k A M n).mkQ.compRight k) ∘ₗ
    (TensorProduct.mk k M (⨂[k]^n A)).flip).compMultilinearMap (tprod k)

private theorem classTensor_apply {n : ℕ} (a : Fin n → A) (m : M) :
    classTensor (k := k) n a m = Submodule.Quotient.mk (m ⊗ₜ tprod k a) :=
  (rfl)

private theorem classTensor_update {n : ℕ} [DecidableEq (Fin n)] (a : Fin n → A) (i : Fin n)
    (x : A) (hx : x ∈ Submodule.span k {(1 : A)}) :
    classTensor (k := k) (M := M) n (Function.update a i x) = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine LinearMap.ext fun m ↦ (Submodule.Quotient.mk_eq_zero _).2 ?_
  exact tmul_tprod_mem_hochschildDegenerateChains_of_eq_algebraMap (i := i) (r := r) m
    (by rw [Function.update_self, Algebra.algebraMap_eq_smul_one])

/-- The inverse of the map from normalized chains to `M ⊗ Ā^{⊗n}`. -/
private def fromReduced (n : ℕ) : M ⊗[k] ⨂[k]^n (A ⧸ Submodule.span k {(1 : A)}) →ₗ[k]
    hochschildChains k A M n ⧸ hochschildDegenerateChains k A M n :=
  TensorProduct.lift (PiTensorProduct.lift ((classTensor n).liftQ
    (fun _ ↦ Submodule.span k {(1 : A)}) classTensor_update)).flip

private theorem fromReduced_tmul_tprod {n : ℕ} (m : M) (a : Fin n → A) :
    fromReduced (k := k) n (m ⊗ₜ tprod k fun i ↦ Submodule.Quotient.mk (a i)) =
      Submodule.Quotient.mk (m ⊗ₜ tprod k a) := by
  rw [fromReduced, TensorProduct.lift.tmul, LinearMap.flip_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.liftQ_apply, classTensor_apply]

variable (k A M) in
/-- **Normalized Hochschild chains are `M ⊗ Ā^{⊗n}`**, with `Ā = A / k·1`. -/
def hochschildNormalizedChainsEquiv (n : ℕ) :
    (hochschildChains k A M n ⧸ hochschildDegenerateChains k A M n) ≃ₗ[k]
      M ⊗[k] ⨂[k]^n (A ⧸ Submodule.span k {(1 : A)}) :=
  LinearEquiv.ofLinearMap
    ((hochschildDegenerateChains k A M n).liftQ (hochschildChainsToReduced k A M n)
      (hochschildDegenerateChains_le_ker n))
    (fromReduced n)
    (by
      refine TensorProduct.ext <| LinearMap.ext fun m ↦ PiTensorProduct.ext <|
        MultilinearMap.ext fun q ↦ ?_
      choose a ha using fun i ↦ (Submodule.span k {(1 : A)}).mkQ_surjective (q i)
      obtain rfl := funext ha
      exact (congrArg _ (fromReduced_tmul_tprod m a)).trans
        (hochschildChainsToReduced_tmul_tprod m a))
    (Submodule.linearMap_qext _ <| hochschildChains_hom_ext fun m a ↦
      (congrArg (fromReduced n) (hochschildChainsToReduced_tmul_tprod m a)).trans
        (fromReduced_tmul_tprod m a))

/-- The identification with `M ⊗ Ā^{⊗n}` on the class of a chain. -/
@[simp]
theorem hochschildNormalizedChainsEquiv_mk {n : ℕ} (x : hochschildChains k A M n) :
    hochschildNormalizedChainsEquiv k A M n (Submodule.Quotient.mk x) =
      hochschildChainsToReduced k A M n x :=
  (rfl)

/-- The inverse of the identification with `M ⊗ Ā^{⊗n}` on pure tensors. -/
@[simp]
theorem hochschildNormalizedChainsEquiv_symm_tmul_tprod {n : ℕ} (m : M) (a : Fin n → A) :
    (hochschildNormalizedChainsEquiv k A M n).symm
        (m ⊗ₜ tprod k fun i ↦ Submodule.Quotient.mk (a i)) =
      Submodule.Quotient.mk (m ⊗ₜ tprod k a) :=
  fromReduced_tmul_tprod m a

variable (k A M) in
/-- **The degenerate chains are the kernel of `M ⊗ A^{⊗n} → M ⊗ Ā^{⊗n}`.** -/
theorem hochschildDegenerateChains_eq_ker (n : ℕ) :
    hochschildDegenerateChains k A M n = LinearMap.ker (hochschildChainsToReduced k A M n) := by
  ext x
  rw [LinearMap.mem_ker, ← hochschildNormalizedChainsEquiv_mk, LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero]

end Degenerate

/-! ### The normalized complex -/

section Complex

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- The degenerate Hochschild chains are the degenerate chains of the Hochschild simplicial
module. -/
theorem degenerateChains_hochschildSimplicial (n : ℕ) :
    (hochschildSimplicial k A M).degenerateChains n = hochschildDegenerateChains k A M n := by
  cases n with
  | zero =>
    exact (hochschildSimplicial k A M).degenerateChains_zero.trans
      (hochschildDegenerateChains_zero k A M).symm
  | succ n =>
    refine Eq.trans ?_ (hochschildDegenerateChains_succ k A M n).symm
    refine (SimplicialObject.degenerateChains_succ _ n).trans (iSup_congr fun i ↦ ?_)
    exact congrArg (fun f ↦ LinearMap.range (ModuleCat.Hom.hom f)) (hochschildSimplicial_σ k A M i)

variable {k A M} in
/-- The Hochschild boundary of a degenerate chain is degenerate. -/
theorem hochschildBoundary_mem_hochschildDegenerateChains {n : ℕ}
    {x : hochschildChains k A M (n + 1)} (hx : x ∈ hochschildDegenerateChains k A M (n + 1)) :
    hochschildBoundary k A M n x ∈ hochschildDegenerateChains k A M n := by
  rw [← degenerateChains_hochschildSimplicial] at hx ⊢
  have h := (hochschildSimplicial k A M).d_mem_degenerateChains hx
  exact (congrArg (· ∈ _) congr(($(hochschildChainComplex_d k A M n)).hom x)).mp h

/-- The boundary of normalized chains, induced by the Hochschild boundary. -/
def hochschildNormalizedBoundary (n : ℕ) :
    (hochschildChains k A M (n + 1) ⧸ hochschildDegenerateChains k A M (n + 1)) →ₗ[k]
      (hochschildChains k A M n ⧸ hochschildDegenerateChains k A M n) :=
  Submodule.mapQ _ _ (hochschildBoundary k A M n)
    fun _ ↦ hochschildBoundary_mem_hochschildDegenerateChains

variable {k A M} in
/-- The boundary of the class of a chain is the class of its Hochschild boundary. -/
@[simp]
theorem hochschildNormalizedBoundary_mk {n : ℕ} (x : hochschildChains k A M (n + 1)) :
    hochschildNormalizedBoundary k A M n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (hochschildBoundary k A M n x) :=
  (rfl)

/-- The **normalized Hochschild chain complex**: the quotient of the Hochschild chain complex by
the degenerate chains. -/
def hochschildNormalizedChainComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  (hochschildSimplicial k A M).normalizedQuotientComplex

/-- The term of degree `n` of the normalized Hochschild chain complex is the quotient of the
`n`-chains by the degenerate ones. -/
def hochschildNormalizedChainComplexXIso (n : ℕ) :
    (hochschildNormalizedChainComplex k A M).X n ≅
      ModuleCat.of k (hochschildChains k A M n ⧸ hochschildDegenerateChains k A M n) :=
  (hochschildSimplicial k A M).normalizedQuotientComplexXIso n ≪≫
    (Submodule.quotEquivOfEq (M := hochschildChains k A M n) _ _
      (degenerateChains_hochschildSimplicial k A M n)).toModuleIso

/-- The quotient map from the Hochschild chain complex to the normalized one. -/
def hochschildNormalizedChainComplexπ :
    hochschildChainComplex k A M ⟶ hochschildNormalizedChainComplex k A M :=
  (hochschildSimplicial k A M).normalizedQuotientComplexπ

/-- In each degree the quotient map sends a chain to its class. -/
@[simp]
theorem hochschildNormalizedChainComplexπ_f_apply {n : ℕ} (x : hochschildChains k A M n) :
    (hochschildNormalizedChainComplexXIso k A M n).hom
        ((hochschildNormalizedChainComplexπ k A M).f n x) = Submodule.Quotient.mk x :=
  congrArg (Submodule.quotEquivOfEq (M := hochschildChains k A M n) _ _
    (degenerateChains_hochschildSimplicial k A M n))
      ((hochschildSimplicial k A M).normalizedQuotientComplexπ_f_apply x)

/-- The quotient map onto the normalized complex is surjective in each degree. -/
theorem hochschildNormalizedChainComplexπ_f_surjective (n : ℕ) :
    Function.Surjective ((hochschildNormalizedChainComplexπ k A M).f n) :=
  (hochschildSimplicial k A M).normalizedQuotientComplexπ_f_surjective n

/-- The quotient map onto the normalized complex is an epimorphism. -/
instance epi_hochschildNormalizedChainComplexπ : Epi (hochschildNormalizedChainComplexπ k A M) :=
  (hochschildSimplicial k A M).epi_normalizedQuotientComplexπ

/-- Under the identifications of the terms, the differential of the normalized complex is induced
by the Hochschild boundary. -/
@[reassoc, elementwise]
theorem hochschildNormalizedChainComplex_d (n : ℕ) :
    (hochschildNormalizedChainComplex k A M).d (n + 1) n ≫
        (hochschildNormalizedChainComplexXIso k A M n).hom =
      (hochschildNormalizedChainComplexXIso k A M (n + 1)).hom ≫
        ModuleCat.ofHom (hochschildNormalizedBoundary k A M n) := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hochschildNormalizedChainComplexπ_f_surjective k A M (n + 1) y
  refine (congrArg (hochschildNormalizedChainComplexXIso k A M n).hom
    (ConcreteCategory.congr_hom
      ((hochschildNormalizedChainComplexπ k A M).comm (n + 1) n) x)).trans ?_
  refine (hochschildNormalizedChainComplexπ_f_apply k A M _).trans ?_
  refine Eq.trans ?_ (congrArg (hochschildNormalizedBoundary k A M n)
    (hochschildNormalizedChainComplexπ_f_apply k A M x)).symm
  exact congrArg Submodule.Quotient.mk
    (ConcreteCategory.congr_hom (hochschildChainComplex_d k A M n) x)

/-- **The normalization theorem for Hochschild chains**: the quotient map onto the normalized
complex is a homotopy equivalence, for every commutative ring `k`, algebra `A` and bimodule
`M`. -/
def homotopyEquivHochschildNormalizedChainComplex :
    HomotopyEquiv (hochschildChainComplex k A M) (hochschildNormalizedChainComplex k A M) :=
  (hochschildSimplicial k A M).homotopyEquivNormalizedQuotientComplex

/-- The homotopy equivalence of the normalization theorem is the quotient map. -/
@[simp]
theorem homotopyEquivHochschildNormalizedChainComplex_hom :
    (homotopyEquivHochschildNormalizedChainComplex k A M).hom =
      hochschildNormalizedChainComplexπ k A M :=
  (hochschildSimplicial k A M).homotopyEquivNormalizedQuotientComplex_hom

/-- The quotient map onto the normalized complex is a quasi-isomorphism. -/
instance quasiIso_hochschildNormalizedChainComplexπ :
    QuasiIso (hochschildNormalizedChainComplexπ k A M) :=
  (hochschildSimplicial k A M).quasiIso_normalizedQuotientComplexπ

/-- **Hochschild homology is the homology of the normalized complex.** -/
def hochschildHomologyNormalizedIso (n : ℕ) :
    hochschildHomology k A M n ≅ (hochschildNormalizedChainComplex k A M).homology n :=
  asIso (HomologicalComplex.homologyMap (hochschildNormalizedChainComplexπ k A M) n)

/-- The identification of homology is induced by the quotient map. -/
@[simp]
theorem hochschildHomologyNormalizedIso_hom (n : ℕ) :
    (hochschildHomologyNormalizedIso k A M n).hom =
      HomologicalComplex.homologyMap (hochschildNormalizedChainComplexπ k A M) n :=
  (rfl)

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
def hochschildNormalizedChainComplexMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    hochschildNormalizedChainComplex k A M ⟶ hochschildNormalizedChainComplex k B N :=
  SimplicialObject.normalizedQuotientComplexMap (hochschildSimplicialMap φ f hl hr)

private theorem hochschildChainComplexMap_eq_map (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    hochschildChainComplexMap φ f hl hr =
      (AlgebraicTopology.alternatingFaceMapComplex _).map (hochschildSimplicialMap φ f hl hr) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <|
    (hochschildChainComplexMap_f_hom φ f hl hr n).trans <| congrArg ModuleCat.Hom.hom <|
      ((AlgebraicTopology.AlternatingFaceMapComplex.map_f _ n).trans
        (hochschildSimplicialMap_app φ f hl hr n)).symm

/-- The quotient map onto the normalized complex is natural in the algebra and the bimodule. -/
@[reassoc]
theorem hochschildNormalizedChainComplexπ_naturality (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    hochschildChainComplexMap φ f hl hr ≫ hochschildNormalizedChainComplexπ k B N =
      hochschildNormalizedChainComplexπ k A M ≫ hochschildNormalizedChainComplexMap φ f hl hr := by
  rw [hochschildChainComplexMap_eq_map]
  exact SimplicialObject.normalizedQuotientComplexπ_naturality _

/-- The homotopy inverse of the quotient map is natural in the algebra and the bimodule. -/
@[reassoc]
theorem homotopyEquivHochschildNormalizedChainComplex_inv_naturality (φ : A →ₐ[k] B)
    (f : M →ₗ[k] N) (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    hochschildNormalizedChainComplexMap φ f hl hr ≫
        (homotopyEquivHochschildNormalizedChainComplex k B N).inv =
      (homotopyEquivHochschildNormalizedChainComplex k A M).inv ≫
        hochschildChainComplexMap φ f hl hr := by
  rw [hochschildChainComplexMap_eq_map]
  exact SimplicialObject.homotopyEquivNormalizedQuotientComplex_inv_naturality _

/-- The identification of Hochschild homology with the homology of the normalized complex is
natural in the algebra and the bimodule. -/
theorem hochschildHomologyNormalizedIso_naturality (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ) :
    ModuleCat.ofHom (hochschildHomologyMap φ f hl hr n) ≫
        (hochschildHomologyNormalizedIso k B N n).hom =
      (hochschildHomologyNormalizedIso k A M n).hom ≫
        HomologicalComplex.homologyMap (hochschildNormalizedChainComplexMap φ f hl hr) n := by
  rw [hochschildHomologyMap_def, ModuleCat.ofHom_hom, hochschildHomologyNormalizedIso_hom,
    hochschildHomologyNormalizedIso_hom, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, hochschildNormalizedChainComplexπ_naturality]

end Functoriality

/-! ### Coefficients in the algebra -/

section SelfCoefficients

variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]

/-- For coefficients in `A` itself, moving the coefficient to the zeroth slot identifies the
normalized chains with `TauCeti.normalizedHochschildChains`. -/
def hochschildNormalizedChainsSelfEquiv (n : ℕ) :
    (hochschildChains k A A n ⧸ hochschildDegenerateChains k A A n) ≃ₗ[k]
      normalizedHochschildChains k A n :=
  hochschildNormalizedChainsEquiv k A A n ≪≫ₗ (normalizedHochschildChains.tensorEquiv k A n).symm

variable {k A}

/-- The identification of the normalized chains sends the class of `x ⊗ a₁ ⊗ ⋯ ⊗ aₙ` to the class
of the tensor with entries `x, a₁, …, aₙ`. -/
@[simp]
theorem hochschildNormalizedChainsSelfEquiv_mk_tmul_tprod {n : ℕ} (x : A) (a : Fin n → A) :
    hochschildNormalizedChainsSelfEquiv k A n (Submodule.Quotient.mk (x ⊗ₜ tprod k a)) =
      normalizedHochschildChains.tensor k A n (Fin.cons x a) := by
  rw [hochschildNormalizedChainsSelfEquiv, LinearEquiv.trans_apply,
    hochschildNormalizedChainsEquiv_mk, hochschildChainsToReduced_tmul_tprod,
    normalizedHochschildChains.tensorEquiv_symm_tmul]

/-- Moving the coefficient to the zeroth slot turns the faces of the Hochschild chains into the
faces `TauCeti.hochschildFace`. -/
theorem hochschildNormalizedChainsSelfEquiv_mk_hochschildChainFace {n : ℕ} (i : Fin (n + 2))
    (x : A) (a : Fin (n + 1) → A) :
    hochschildNormalizedChainsSelfEquiv k A n
        (Submodule.Quotient.mk (hochschildChainFace k A A n i (x ⊗ₜ tprod k a))) =
      normalizedHochschildChains.tensor k A n (hochschildFace i (Fin.cons x a)) := by
  induction i using Fin.cases with
  | zero =>
    rw [hochschildChainFace_zero_tmul_tprod, hochschildNormalizedChainsSelfEquiv_mk_tmul_tprod,
      ← Fin.castSucc_zero (n := n + 1), hochschildFace_castSucc, Fin.castSucc_zero (n := n + 1),
      Fin.contractNth_zero_cons, op_smul_eq_mul]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hochschildChainFace_last_tmul_tprod,
        hochschildNormalizedChainsSelfEquiv_mk_tmul_tprod, hochschildFace_last, ← Fin.succ_last,
        Fin.cons_succ, Fin.cons_zero, smul_eq_mul]
      simp only [Fin.init_def, Fin.cons_succ]
    | cast j =>
      rw [hochschildChainFace_castSucc_succ_tmul_tprod,
        hochschildNormalizedChainsSelfEquiv_mk_tmul_tprod, Fin.succ_castSucc,
        hochschildFace_castSucc, ← Fin.succ_castSucc, Fin.contractNth_succ_cons]

/-- Moving the coefficient to the zeroth slot turns the normalized Hochschild boundary into
`TauCeti.normalizedHochschildChains.b`. -/
theorem hochschildNormalizedChainsSelfEquiv_hochschildNormalizedBoundary {n : ℕ}
    (x : hochschildChains k A A (n + 1) ⧸ hochschildDegenerateChains k A A (n + 1)) :
    hochschildNormalizedChainsSelfEquiv k A n (hochschildNormalizedBoundary k A A n x) =
      normalizedHochschildChains.b k A n (hochschildNormalizedChainsSelfEquiv k A (n + 1) x) := by
  have h : (hochschildNormalizedChainsSelfEquiv k A n).toLinearMap ∘ₗ
        hochschildNormalizedBoundary k A A n =
      normalizedHochschildChains.b k A n ∘ₗ
        (hochschildNormalizedChainsSelfEquiv k A (n + 1)).toLinearMap := by
    refine Submodule.linearMap_qext _ <| hochschildChains_hom_ext fun y a ↦ ?_
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_toLinearMap,
      hochschildNormalizedBoundary_mk, hochschildNormalizedChainsSelfEquiv_mk_tmul_tprod,
      normalizedHochschildChains.b_tensor, hochschildBoundary_apply]
    rw [← Submodule.mkQ_apply, map_sum, map_sum]
    simp only [map_zsmul, Submodule.mkQ_apply,
      hochschildNormalizedChainsSelfEquiv_mk_hochschildChainFace]
  exact LinearMap.congr_fun h x

variable (k A) in
/-- **For coefficients in `A` itself, the normalized Hochschild chain complex is
`TauCeti.normalizedHochschildChains.chainComplex`.** -/
def hochschildNormalizedChainComplexSelfIso :
    hochschildNormalizedChainComplex k A A ≅ normalizedHochschildChains.chainComplex k A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ hochschildNormalizedChainComplexXIso k A A n ≪≫
      (hochschildNormalizedChainsSelfEquiv k A n).toModuleIso ≪≫
        (normalizedHochschildChains.chainComplexXIso k A n).symm)
    fun i j hij ↦ by
      obtain rfl : j + 1 = i := hij
      rw [← cancel_mono (normalizedHochschildChains.chainComplexXIso k A j).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        normalizedHochschildChains.chainComplex_d, Iso.inv_hom_id_assoc,
        hochschildNormalizedChainComplex_d_assoc]
      exact whisker_eq _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
        (hochschildNormalizedChainsSelfEquiv_hochschildNormalizedBoundary x).symm

/-- In each degree the comparison of complexes moves the coefficient to the zeroth slot. -/
@[simp]
theorem hochschildNormalizedChainComplexSelfIso_hom_f_apply {n : ℕ}
    (x : (hochschildNormalizedChainComplex k A A).X n) :
    (normalizedHochschildChains.chainComplexXIso k A n).hom
        ((hochschildNormalizedChainComplexSelfIso k A).hom.f n x) =
      hochschildNormalizedChainsSelfEquiv k A n
        ((hochschildNormalizedChainComplexXIso k A A n).hom x) :=
  Iso.inv_hom_id_apply _ _

variable (k A) in
/-- **Hochschild homology of `A` is the homology of
`TauCeti.normalizedHochschildChains.chainComplex`**, on which Connes' operator acts. -/
def hochschildHomologySelfIso (n : ℕ) :
    hochschildHomology k A A n ≅ (normalizedHochschildChains.chainComplex k A).homology n :=
  hochschildHomologyNormalizedIso k A A n ≪≫
    HomologicalComplex.homologyMapIso (hochschildNormalizedChainComplexSelfIso k A) n

end SelfCoefficients

end TauCeti
