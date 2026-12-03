/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf
public import TauCeti.CategoryTheory.Limits.Shapes.SingleObj
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Retract
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The partial virtual complexes are homotopy K-sheaves

Let `𝒜` be an implicit atlas of virtual dimension `d` on a locally compact Hausdorff space `X`,
with or without boundary, through its core `TauCeti.ImplicitAtlas.Core`, and
let `I ⊆ J ⊆ B` be finite sets of indices. The partial virtual complex `R_IJ` of `𝒜`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`) is the K-presheaf of cochain complexes

`K ↦ C_(d + m_B - •)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`

of invariant relative chains on the deformation space `D_(I,J,B)`, relative to the complement of
the support `Z_K` of `K`. This file proves that it is a homotopy K-sheaf
(`TauCeti.ImplicitAtlas.Core.isHomotopyKSheaf_partialVirtualComplex`), for coefficients in a
commutative ring `k` in which the orders of the isotropy groups are units. This is the first part of
Pardon's partial purity (Pardon, Section 4.3): it is the hypothesis under which the sheaf theory of
homotopy K-sheaves, and with it the comparison of virtual and Čech cohomology, applies to the
partial complexes. The argument has two steps.

* **Relative chains along the supports.** Before taking invariants, the complexes
  `C_(d + m_B - •)(D, D ∖ Z_K; o_(E_B)^∨)` are relative singular chains along the closed sets
  `Z_K ⊆ D` (`TauCeti.localChainKPresheaf`), and they form a homotopy K-sheaf by Pardon's
  Lemma A.6.3 (`TauCeti.isHomotopyKSheaf_localChainKPresheaf`). Its hypotheses on `K ↦ Z_K` hold:
  `Z_K` is the set of points `(0, t, x)` with `ψ_∅J(x) ∈ K`, a preimage of `K`, so it is empty for
  `K = ∅` and takes unions to unions and intersections to intersections
  (`TauCeti.ImplicitAtlas.Core.deformationSupport_union`,
  `TauCeti.ImplicitAtlas.Core.deformationSupport_inter`); it is closed
  (`TauCeti.ImplicitAtlas.Core.isClosed_deformationSupport`); and a compact set `T ⊆ D` disjoint
  from `Z_K` is disjoint from `Z_L` for a compact neighbourhood `L` of `K`
  (`TauCeti.ImplicitAtlas.Core.exists_mem_compactNhds_disjoint_deformationSupport`), since the
  points of `T` with `e = 0` lie over a compact subset of `X` disjoint from `K`.
* **Invariants.** When the order of `Γ_B` is a unit of `k`, averaging over `Γ_B` retracts the
  chains onto the invariant chains, naturally in the pair
  (`CategoryTheory.Limits.SingleObj.limRetract`). So `R_IJ` is a retract of the K-presheaf of all
  chains (`TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract`), and a retract of a homotopy
  K-sheaf is a homotopy K-sheaf (`TopCat.KPresheaf.IsHomotopyKSheaf.of_retract`).

The same holds for the invariant chains placed in the cochain degrees `n - •` for any integer `n`
(`TauCeti.ImplicitAtlas.Core.isHomotopyKSheaf_deformationPairPresheaf_comp_invariantChainsFunctor`).
Neither step uses more of the deformation pairs than an action of `Γ_B` on a space `Y` and an
invariant family of supports `K ↦ Z_K` in it satisfying the hypotheses of Lemma A.6.3, so both are
proved for the pairs `(Y, Y ∖ Z_K)` along any such family
(`TauCeti.ImplicitAtlas.supportPairPresheaf`,
`TauCeti.ImplicitAtlas.isHomotopyKSheaf_supportPairPresheaf_comp_invariantChainsFunctor`); the
physical boundary pieces of the deformation spaces of an atlas with boundary are another instance.
In the flag total of the virtual cochain complex, a flag of length `p` reads the partial complexes
in cochain degrees `d + m_B - p - •`.

The purity of the partial complexes of a locally orientable atlas, and their uniform lower bound,
are not treated here.

## Main results

* `TauCeti.ImplicitAtlas.supportPairChainsIso`: before taking invariants, the chains of the pairs
  `(Y, Y ∖ Z_K)` along an equivariant family of supports are the relative chains along `Z_K`.
* `TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract`: their invariant chains are a retract
  of the K-presheaf of relative chains along the supports.
* `TauCeti.ImplicitAtlas.isHomotopyKSheaf_supportPairPresheaf_comp_invariantChainsFunctor`: their
  invariant chains, in any cochain degrees, are a homotopy K-sheaf.
* `TauCeti.ImplicitAtlas.Core.isHomotopyKSheaf_deformationPairPresheaf_comp_invariantChainsFunctor`:
  the invariant chains of the deformation pairs, in any cochain degrees, are a homotopy K-sheaf.
* `TauCeti.ImplicitAtlas.Core.isHomotopyKSheaf_partialVirtualComplex`: the partial virtual complex
  is a homotopy K-sheaf.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.3 (partial purity),
  Definition A.2.5 (homotopy K-sheaves) and Lemma A.6.3 (relative singular chains).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module Set

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]

/-! ### Invariant chains along an equivariant family of supports -/

section SupportPairs

variable {B : Finset A} (Y : Type u) [TopologicalSpace Y] [MulAction ((α : B) → Γ α) Y]
  [ContinuousConstSMul ((α : B) → Γ α) Y] (Z : Compacts (TopCat.of X) →o Set Y)
  (hZ : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ)

/-- **The pairs along an equivariant family of supports.** For a space `Y` with a continuous action
of `Γ_B` and a monotone family `K ↦ Z_K` of subsets of `Y`, indexed by the compact subsets of `X`,
whose complements are invariant, the pairs `(Y, Y ∖ Z_K)` with the action of `Γ_B`, as a
contravariant functor of `K`, whose restrictions are induced by the identity of `Y`. The
deformation pairs of an implicit atlas are of this form
(`TauCeti.ImplicitAtlas.Core.deformationPairPresheaf_eq_supportPairPresheaf`). -/
-- The body is exposed so that the values are definitionally the pairs `(Y, Y ∖ Z_K)`: the
-- deformation pairs agree with them definitionally only then.
@[expose, simps]
def supportPairPresheaf :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) where
  obj K := TopPair.ofSubsetActionFunctor (TopCat.of Y) _ (Z K.unop)ᶜ fun g ↦ hZ g K.unop
  map h :=
    { app _ := TopPair.ofSubsetMap (𝟙 _) (compl_subset_compl.2 (Z.monotone (leOfHom h.unop)))
      naturality x y g := by
        obtain rfl : x = SingleObj.star _ := rfl
        obtain rfl : y = SingleObj.star _ := rfl
        rw [TopPair.ofSubsetActionFunctor_map, TopPair.ofSubsetActionFunctor_map]
        -- Both composites have ambient map `g • ·`, as the restriction is the identity.
        exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq
          (h := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl) .. }
  map_id _ := NatTrans.ext (funext fun _ ↦ TopPair.ofSubsetMap_id _)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm)

variable (k : Type u) [CommRing k]

variable (ρ) in
/-- The relative chains of the pairs `(Y, Y ∖ Z_K)` with coefficients in `o_(E_B)^∨`, before taking
invariants, are the relative chains along the supports `Z_K`. -/
def supportPairChainsIso (n : ℤ) :
    supportPairPresheaf Y Z hZ ⋙ TopPair.diagonalChainActionFunctor
        (partialVirtualCoefficients ρ k B) ⋙
      (evaluation _ _).obj (SingleObj.star _) ⋙
        (ComplexShape.embeddingUpIntLE n).extendFunctor (ModuleCat.{u} k) ≅
      localChainKPresheaf ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) Z n :=
  NatIso.ofComponents
    (fun K ↦ ((ComplexShape.embeddingUpIntLE n).extendFunctor (ModuleCat.{u} k)).mapIso
      (eqToIso (TopPair.singularChainComplexFunctor_obj_obj _ _)))
    fun {K L} h ↦ by
      have key : (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
          ((supportPairPresheaf Y Z hZ).map h)).app (SingleObj.star _) ≫
            eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) =
          eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
            localChainRestriction _ (Z.monotone (leOfHom h.unop)) := by
        rw [TopPair.diagonalChainActionMap_app_comp_eqToHom, supportPairPresheaf_map_app,
          localChainRestriction_def]
        -- the coefficients `((L.prod' P).obj _).1` of the diagonal action are `L.obj _`
        rfl
      let ext := (ComplexShape.embeddingUpIntLE n).extendFunctor (ModuleCat.{u} k)
      exact (ext.map_comp _ _).symm.trans ((ext.congr_map key).trans (ext.map_comp _ _))

variable {k} (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

variable (ρ) in
/-- **The invariant chains along the supports are a retract of the relative chains.** When the
orders of the isotropy groups are units of `k`, averaging over `Γ_B` retracts the relative chains
`C_(n - •)(Y, Y ∖ Z_K; o_(E_B)^∨)` onto the invariant chains, naturally in the compact set `K`, in
the cochain degrees `n - •` for every integer `n`. -/
def supportPairInvariantChainsRetract (n : ℤ) :
    Retract (supportPairPresheaf Y Z hZ ⋙ invariantChainsFunctor ρ k B n)
      (localChainKPresheaf ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) Z n) :=
  letI := Fintype.ofFinite ((α : B) → Γ α)
  let Φ := supportPairPresheaf Y Z hZ ⋙
    TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B)
  let ext := (ComplexShape.embeddingUpIntLE n).extendFunctor (ModuleCat.{u} k)
  -- the order of `Γ_B = ∏_(α ∈ B) Γ_α` is a unit, as the orders of the `Γ_α` are
  have hB : IsUnit (Fintype.card ((α : B) → Γ α) : k) := by
    rw [← Nat.card_eq_fintype_card]
    exact isUnit_natCard_pi_iff.2 fun α ↦ hΓ α
  let r := SingleObj.limRetract (C := ChainComplex (ModuleCat.{u} k) ℕ) hB
  -- the source is `(Φ ⋙ lim) ⋙ ext` by the definition of `invariantChainsFunctor`
  ((r.map ((Functor.whiskeringLeft _ _ _).obj Φ)).map
    ((Functor.whiskeringRight _ _ _).obj ext)).trans
      (Retract.ofIso (supportPairChainsIso ρ Y Z hZ k n))

omit [DecidableEq A] in
include hΓ in
/-- **The invariant chains along an equivariant family of supports are homotopy K-sheaves.** For
coefficients in a commutative ring in which the orders of the isotropy groups are units, the
invariant relative chains `K ↦ C_(n - •)(Y, Y ∖ Z_K; o_(E_B)^∨)^(Γ_B)`, in the cochain degrees
`n - •` for any integer `n`, form a homotopy K-sheaf as soon as the supports satisfy the hypotheses
of Pardon's Lemma A.6.3 (`TauCeti.isHomotopyKSheaf_localChainKPresheaf`): they are a retract of the
relative chains along the supports, which form one by that lemma. -/
theorem isHomotopyKSheaf_supportPairPresheaf_comp_invariantChainsFunctor [T2Space X]
    (hbot : Z ⊥ = ∅)
    (hsup : ∀ K L, Z (K ⊔ L) ⊆ Z K ∪ Z L) (hinf : ∀ K L, Z K ∩ Z L ⊆ Z (K ⊓ L))
    (hclosed : ∀ K, IsClosed (Z K))
    (hnhds : ∀ (K : Compacts (TopCat.of X)) (S : Set Y), IsCompact S → Disjoint S (Z K) →
      ∃ L ∈ K.compactNhds, Disjoint S (Z L)) (n : ℤ) :
    TopCat.KPresheaf.IsHomotopyKSheaf
      (supportPairPresheaf Y Z hZ ⋙ invariantChainsFunctor ρ k B n) :=
  (isHomotopyKSheaf_localChainKPresheaf ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
      Z _ hbot hsup hinf hclosed hnhds).of_retract
    (supportPairInvariantChainsRetract ρ Y Z hZ hΓ n)

end SupportPairs

namespace Core

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-! ### The supports along the compact sets of the base -/

/-- The support `Z_K ⊆ D_(I,J,B)` as a monotone function of the compact set `K ⊆ X`. -/
-- The body is exposed so that membership in `Z_K` reads as membership in `deformationSupport`
-- in the statement of `deformationPairPresheaf_eq_supportPairPresheaf`.
@[expose]
def deformationSupportHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Compacts (TopCat.of X) →o Set (𝒜.deformationSpace I hJB) :=
  ⟨fun K ↦ 𝒜.deformationSupport I hJB K, fun _ _ h ↦ deformationSupport_mono h⟩

@[simp]
theorem deformationSupportHom_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    𝒜.deformationSupportHom I hJB K = 𝒜.deformationSupport I hJB K :=
  (rfl)

/-- The deformation pairs `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` are the pairs along the equivariant
family of supports `K ↦ Z_K` of the deformation space. -/
theorem deformationPairPresheaf_eq_supportPairPresheaf (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    𝒜.deformationPairPresheaf I hJB = supportPairPresheaf (𝒜.deformationSpace I hJB)
      (𝒜.deformationSupportHom I hJB)
      (fun g _ p hp ↦ (deformationAction_mem_deformationSupport_iff g p).not.2 hp) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun K L h ↦ NatTrans.ext (funext fun Y ↦ ?_)
  -- Both restrictions are the maps of pairs induced by the identity of `D_(I,J,B)`.
  simp only [deformationPairPresheaf_map, deformationPairRestriction_app]
  rfl

/-! ### The partial virtual complexes are homotopy K-sheaves -/

section Complexes

variable {k : Type u} [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

include hΓ in
/-- **The invariant chains of the deformation pairs are homotopy K-sheaves.** For an implicit
atlas on a locally compact Hausdorff space and coefficients in a commutative ring in which the
orders of the isotropy groups are units, the invariant relative chains
`K ↦ C_(n - •)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`, in the cochain degrees `n - •`
for any integer `n`, form a homotopy K-sheaf: they are a retract of the relative chains along the
supports `Z_K`, which form one by Pardon's Lemma A.6.3. -/
theorem isHomotopyKSheaf_deformationPairPresheaf_comp_invariantChainsFunctor [T2Space X]
    [LocallyCompactSpace X] (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (n : ℤ) :
    TopCat.KPresheaf.IsHomotopyKSheaf
      (𝒜.deformationPairPresheaf I hJB ⋙ invariantChainsFunctor ρ k B n) := by
  rw [deformationPairPresheaf_eq_supportPairPresheaf]
  exact isHomotopyKSheaf_supportPairPresheaf_comp_invariantChainsFunctor _ _ _ hΓ
    deformationSupport_empty (fun K L ↦ (deformationSupport_union (K : Set X) L).subset)
    (fun K L ↦ (deformationSupport_inter (K : Set X) L).superset)
    (fun K ↦ isClosed_deformationSupport K.isCompact.isClosed)
    (fun K _ hS hSK ↦ 𝒜.exists_mem_compactNhds_disjoint_deformationSupport K hS hSK) n

include hΓ in
/-- **The partial virtual complexes are homotopy K-sheaves** (Pardon, Section 4.3). For an implicit
atlas on a locally compact Hausdorff space and coefficients in a commutative ring in which the
orders of the isotropy groups are units, the partial virtual complex
`K ↦ C_(d + m_B - •)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)` is a homotopy K-sheaf: it is a
retract of the relative chains along the supports `Z_K`, which form one by Pardon's
Lemma A.6.3. -/
theorem isHomotopyKSheaf_partialVirtualComplex [T2Space X] [LocallyCompactSpace X] (d : ℤ)
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (𝒜.partialVirtualComplex k d I hJB).IsHomotopyKSheaf :=
  𝒜.isHomotopyKSheaf_deformationPairPresheaf_comp_invariantChainsFunctor hΓ I hJB _

end Complexes

end Core

end TauCeti.ImplicitAtlas
