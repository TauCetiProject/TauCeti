/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.CategoryTheory.Action.EssentiallySmall
public import TauCeti.CategoryTheory.Semisimple.GrothendieckRing
public import TauCeti.RepresentationTheory.Dual
public import TauCeti.RepresentationTheory.FDRep.Rigid
public import TauCeti.RepresentationTheory.Maschke
public import TauCeti.RepresentationTheory.Simple.Basic
public import TauCeti.RepresentationTheory.Tensor.Power
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import TauCeti.CategoryTheory.Action.Monoidal
import TauCeti.Combinatorics.Quiver.Reachable
import TauCeti.LinearAlgebra.Determinant.FiniteOrder
import TauCeti.LinearAlgebra.Matrix.Communication
import TauCeti.RepresentationTheory.CharacterTable.Degree.Basic
import TauCeti.RepresentationTheory.CharacterTable.TensorGeneration
import TauCeti.RepresentationTheory.FDRep.Semisimple
import TauCeti.RepresentationTheory.FDRep.TensorHomVanishing
import TauCeti.RepresentationTheory.InvariantForm.Determinant
import TauCeti.RepresentationTheory.Simple.FDRepClasses
import TauCeti.RepresentationTheory.SplitRankTwo

/-!
# The McKay matrix and tensor-power multiplicities

For `V : FDRep k G`, `FDRep.mckayMatrix V` (`V.mckayMatrix`) is the matrix on
`TauCeti.SimpleFDRepClasses k G` with `(c₁, c₂)` entry `dim_k Hom_G(X, V ⊗ Y)` for `c₁ = [X]`
and `c₂ = [Y]` (the multiplicity of `c₁` in `V ⊗ Y` under split semisimplicity: `k` alg. closed
with `|G|` invertible). We establish loop-freeness (nontrivial finite `G`, faithful `2`-dim `V` of
`det = 1`, `k` alg. closed of char `0`), duality `(V.mckayMatrix)ᵀ = (ᘁV).mckayMatrix` when
`|G|` is invertible in `k` and hence symmetry when `V` is also self-dual (including the
rank-two determinant-`1` case), comparison with `(TauCeti.fusionMatrix k [V])ᵀ` (invertible `|G|`)
and `Algebra.leftMulMatrix` on `SplitK0` (`k` alg. closed, nonzero `|G|`), the eigenvector
equations `M *ᵥ δ = (dim V) • δ` and `δ ᵥ* M = (dim V) • δ`,
`(V.tensorPower n).mckayMatrix = V.mckayMatrix ^ n` (under split semisimplicity), and reachability
to the trivial class for finite `G` and faithful complex `V`.

## Main definitions and results

* `FDRep.mckayMatrix`: `(c₁, c₂) ↦ c₁.finrankHom (V ⊗ Y)` for `c₂ = [Y]`, with
  `mckayMatrix_apply_mk`, `mckayMatrix_mk_mk`, `mckayMatrix_apply_trivial`, `mckayMatrix_zero`,
  `mckayMatrix_biprod`, `mckayMatrix_tensorUnit`, `mckayMatrix_tensor`, and `mckayMatrix_res_apply`.
* `FDRep.finrank_hom_tensor_self_eq_zero_of_finrank_eq_two_of_faithful_of_det_eq_one` and
  `FDRep.mckayMatrix_apply_self_eq_zero_of_finrank_eq_two_of_faithful_of_det_eq_one`:
  loop-freeness for faithful `2`-dim determinant-`1` representations of nontrivial finite groups
  over an alg. closed field of char `0`.
* `FDRep.transpose_mckayMatrix`, `FDRep.isSymm_mckayMatrix_of_equiv_dual`, and
  `FDRep.isSymm_mckayMatrix_of_finrank_eq_two_of_det_eq_one`: transpose when `|G|` is invertible in
  `k`, and symmetry when `V` is also self-dual (including the rank-two determinant-`1` case).
* `FDRep.reindex_mckayMatrix_eq_transpose_fusionMatrix` and
  `FDRep.reindex_mckayMatrix_map_natCast_eq_leftMulMatrix`: bridges to `fusionMatrix` (`|G|`
  invertible) and `Algebra.leftMulMatrix` on `SplitK0` (`k` alg. closed, nonzero `|G|`).
* `FDRep.sum_mckayMatrix_mul_finrank_left`, `FDRep.sum_mckayMatrix_mul_finrank`,
  `FDRep.finrank_vecMul_mckayMatrix`, and `FDRep.mckayMatrix_mulVec_finrank`: eigenvector equations
  (so `Nat.cast ∘ δ` is a null vector of `(dim V) I - M`, `k` alg. closed, `|G|` invertible).
* `FDRep.mckayMatrix_tensorPower`: tensor-power multiplicities under split semisimplicity.
* `FDRep.reflTransGen_mckayMatrix_trivial`: reachability to `SimpleFDRepClasses.trivial ℂ G`.

## References

* J. McKay, *Graphs, singularities, and finite groups*, Proc. Symp. Pure Math. **37** (1980),
  183–186.
* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*, Pacific J.
  Math. **118** (1985), 587–598.
-/

public section

open CategoryTheory MonoidalCategory Finset
open scoped Matrix TensorProduct

universe u v w

namespace FDRep

section McKayMatrix

open TauCeti

variable {k : Type u} {G : Type v} [Field k]

/-- **The McKay matrix** of `V : FDRep k G`, indexed by `SimpleFDRepClasses k G`, with
`(c₁, c₂)` entry `dim_k Hom_G(X, V ⊗ Y)` for representatives `c₁ = [X]` and `c₂ = [Y]` (the
multiplicity of `c₁` in `V ⊗ Y` under split semisimplicity). -/
noncomputable def mckayMatrix [Monoid G] (V : FDRep k G) :
    Matrix (SimpleFDRepClasses k G) (SimpleFDRepClasses k G) ℕ :=
  fun c₁ c₂ ↦ c₂.lift (fun Y ↦ c₁.finrankHom (V ⊗ Y)) fun _ _ _ _ ⟨iso⟩ ↦
    c₁.finrankHom_congr (whiskerLeftIso V iso)

/-- Entry `(c₁, mk Y)` of `mckayMatrix V` is `c₁.finrankHom (V ⊗ Y)`. -/
@[simp]
theorem mckayMatrix_apply_mk [Monoid G] (V : FDRep k G) (c₁ : SimpleFDRepClasses k G)
    (Y : FDRep k G) [Simple Y] :
    mckayMatrix V c₁ (SimpleFDRepClasses.mk Y) = c₁.finrankHom (V ⊗ Y) :=
  SimpleFDRepClasses.lift_mk Y

/-- Entry `(mk X, mk Y)` of `mckayMatrix V` is `dim_k Hom_G(X, V ⊗ Y)`. -/
theorem mckayMatrix_mk_mk [Monoid G] (V X Y : FDRep k G) [Simple X] [Simple Y] :
    mckayMatrix V (SimpleFDRepClasses.mk X) (SimpleFDRepClasses.mk Y) =
      Module.finrank k (X ⟶ V ⊗ Y) := by
  rw [mckayMatrix_apply_mk, SimpleFDRepClasses.finrankHom_mk]

/-- Entry `(c, trivial)` of `mckayMatrix V` is `c.finrankHom V` (the multiplicity of `c` in `V`
under split semisimplicity). -/
@[simp]
theorem mckayMatrix_apply_trivial [Monoid G] (V : FDRep k G) (c : SimpleFDRepClasses k G) :
    mckayMatrix V c (SimpleFDRepClasses.trivial k G) = c.finrankHom V := by
  rw [← SimpleFDRepClasses.mk_tensorUnit, mckayMatrix_apply_mk]
  exact c.finrankHom_congr (ρ_ V)

/-- Isomorphic objects in `FDRep k G` have the same McKay matrix. -/
theorem mckayMatrix_congr [Monoid G] {V₁ V₂ : FDRep k G} (iso : V₁ ≅ V₂) :
    mckayMatrix V₁ = mckayMatrix V₂ := by
  ext c₁ c₂; induction c₂ using SimpleFDRepClasses.ind with | h Y hY =>
    rw [mckayMatrix_apply_mk, mckayMatrix_apply_mk]
    exact c₁.finrankHom_congr (whiskerRightIso iso Y)

/-- **Naturality of the McKay matrix under a monoid isomorphism.** Pulling back the McKay matrix of
the restriction of `V : FDRep k G₂` along `φ : G₁ ≃* G₂` via `SimpleFDRepClasses.resEquiv k φ`
recovers `mckayMatrix V`. -/
@[simp]
theorem mckayMatrix_res_apply {k : Type u} {G₁ : Type v} {G₂ : Type w} [Field k]
    [Monoid G₁] [Monoid G₂] (φ : G₁ ≃* G₂) (V : FDRep k G₂)
    (c₁ c₂ : SimpleFDRepClasses k G₂) :
    mckayMatrix ((Action.res (FGModuleCat.{u} k) (φ : G₁ →* G₂)).obj V)
        (SimpleFDRepClasses.resEquiv k φ c₁) (SimpleFDRepClasses.resEquiv k φ c₂) =
      mckayMatrix V c₁ c₂ := by
  induction c₂ using SimpleFDRepClasses.ind with | h Y hY =>
    rw [SimpleFDRepClasses.resEquiv_mk, mckayMatrix_apply_mk, mckayMatrix_apply_mk,
      (SimpleFDRepClasses.resEquiv k φ c₁).finrankHom_congr
        (Functor.Monoidal.μIso (Action.res (FGModuleCat.{u} k) (φ : G₁ →* G₂)) V Y),
      SimpleFDRepClasses.finrankHom_resEquiv]

open scoped ZeroObject in
/-- **Zero law for the McKay matrix.** -/
@[simp]
theorem mckayMatrix_zero [Monoid G] : mckayMatrix (0 : FDRep k G) = 0 := by
  ext c₁ c₂; induction c₂ using SimpleFDRepClasses.ind with | h Y hY =>
    rw [mckayMatrix_apply_mk, Matrix.zero_apply]
    have hzero : Limits.IsZero ((0 : FDRep k G) ⊗ Y) :=
      (MonoidalCategory.tensorRight Y).map_isZero (Limits.isZero_zero (FDRep k G))
    rw [c₁.finrankHom_congr hzero.isoZero, SimpleFDRepClasses.finrankHom_zero]

/-- **Additivity on biproducts for the McKay matrix.** -/
@[simp]
theorem mckayMatrix_biprod [Monoid G] (V₁ V₂ : FDRep k G) :
    mckayMatrix (V₁ ⊞ V₂) = mckayMatrix V₁ + mckayMatrix V₂ := by
  ext c₁ c₂; induction c₂ using SimpleFDRepClasses.ind with | h Y hY =>
    let _ := Limits.preservesBinaryBiproducts_of_preservesBiproducts
      (MonoidalCategory.tensorRight Y)
    rw [mckayMatrix_apply_mk, Matrix.add_apply, mckayMatrix_apply_mk, mckayMatrix_apply_mk]
    exact (c₁.finrankHom_congr ((MonoidalCategory.tensorRight Y).mapBiprod V₁ V₂)).trans
      (c₁.finrankHom_biprod (V₁ ⊗ Y) (V₂ ⊗ Y))

/-- **Identity law for the McKay matrix** over an algebraically closed field. -/
@[simp]
theorem mckayMatrix_tensorUnit [IsAlgClosed k] [Monoid G]
    [DecidableEq (SimpleFDRepClasses k G)] : mckayMatrix (𝟙_ (FDRep k G)) = 1 := by
  ext c₁ c₂; induction c₂ using SimpleFDRepClasses.ind with | h Y hY =>
    rw [mckayMatrix_apply_mk, c₁.finrankHom_congr (λ_ Y), c₁.finrankHom_simple Y,
      Matrix.one_apply]

/-- **Transpose of the McKay matrix.** When `|G|` is invertible in `k`, `(mckayMatrix V)ᵀ` is the
McKay matrix of the categorical left dual `ᘁV`. -/
@[simp]
theorem transpose_mckayMatrix [Group G] [Invertible (Nat.card G : k)] (V : FDRep k G) :
    (mckayMatrix V).transpose = mckayMatrix (ᘁV : FDRep k G) := by
  ext c₁ c₂; induction c₁ using SimpleFDRepClasses.ind with | h X hX =>
  induction c₂ using SimpleFDRepClasses.ind with | h Y hY =>
    rw [Matrix.transpose_apply, mckayMatrix_mk_mk, mckayMatrix_mk_mk]
    exact FDRep.finrank_hom_tensor_leftDual V Y X

/-- **Bridge between the McKay matrix and the fusion matrix.** When `|G|` is invertible in `k`,
for any simple object `V : FDRep k G`, reindexing `mckayMatrix V` along
`SimpleFDRepClasses.equivSimpleClasses` gives the transpose of `TauCeti.fusionMatrix`. -/
theorem reindex_mckayMatrix_eq_transpose_fusionMatrix [Group G] [Invertible (Nat.card G : k)]
    (V : FDRep k G) [Simple V] :
    Matrix.reindex (SimpleFDRepClasses.equivSimpleClasses k G)
        (SimpleFDRepClasses.equivSimpleClasses k G) (mckayMatrix V) =
      (fusionMatrix k (SimpleClasses.classOf V)).transpose := by
  ext S T
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    fusionMatrix_apply, fusionCoeff_def, SimpleFDRepClasses.equivSimpleClasses_symm_apply,
    mckayMatrix_mk_mk]
  rw [FDRep.finrank_hom_comm]
  exact (Linear.homCongr k (whiskerRightIso (SimpleClasses.classOfReprIso V).symm T.repr)
    (Iso.refl S.repr)).finrank_eq

/-- **Bridge between the McKay matrix and the representation ring.** Over an algebraically closed
field `k` in which `|G|` is nonzero, for any `V : FDRep k G` (not necessarily simple), reindexing
the integer-cast McKay matrix along `SimpleFDRepClasses.equivSimpleClasses` gives the matrix of
left multiplication by `SplitK0.of V` in `SplitK0.simpleBasis (FDRep k G)`. -/
theorem reindex_mckayMatrix_map_natCast_eq_leftMulMatrix [IsAlgClosed k] [Group G]
    [NeZero (Nat.card G : k)] [Fintype (SimpleClasses (FDRep k G))]
    [DecidableEq (SimpleClasses (FDRep k G))] (V : FDRep k G) :
    Matrix.reindex (SimpleFDRepClasses.equivSimpleClasses k G)
        (SimpleFDRepClasses.equivSimpleClasses k G) ((mckayMatrix V).map (Nat.cast : ℕ → ℤ)) =
      Algebra.leftMulMatrix (SplitK0.simpleBasis (FDRep k G)) (SplitK0.of V) := by
  ext S T
  simp [Algebra.leftMulMatrix_eq_repr_mul, SimpleFDRepClasses.equivSimpleClasses_symm_apply,
    finrank_hom_simple_eq_simpleMultiplicities (k := k), SimpleClasses.classOf_repr]

/-- **Symmetry of the McKay matrix** for a self-dual representation when `|G|` is invertible in
`k`. -/
theorem isSymm_mckayMatrix_of_equiv_dual [Group G] [Invertible (Nat.card G : k)] {V : FDRep k G}
    (he : Nonempty (_root_.Representation.Equiv V.ρ (_root_.Representation.dual V.ρ))) :
    (mckayMatrix V).IsSymm := by
  obtain ⟨e⟩ := he; rw [Matrix.IsSymm, transpose_mckayMatrix]
  exact mckayMatrix_congr (isoLeftDualOfEquivDual e).symm

/-- **Symmetry of the McKay matrix** for a two-dimensional representation of determinant `1` when
`|G|` is invertible in `k`. -/
theorem isSymm_mckayMatrix_of_finrank_eq_two_of_det_eq_one [Group G] [Invertible (Nat.card G : k)]
    {V : FDRep k G} (hdim : Module.finrank k V = 2) (hdet : ∀ g : G, LinearMap.det (V.ρ g) = 1) :
    (mckayMatrix V).IsSymm :=
  isSymm_mckayMatrix_of_equiv_dual
    (_root_.Representation.nonempty_equiv_dual_of_finrank_eq_two_of_det_eq_one V.ρ hdim hdet)

/-- **Loop-freeness of the McKay graph.** For a nontrivial finite group `G` and a faithful
two-dimensional representation `V : FDRep k G` of determinant `1` over an algebraically closed
field `k` of characteristic zero, `dim_k Hom_G(X, V ⊗ X) = 0` for every simple `X`. -/
theorem finrank_hom_tensor_self_eq_zero_of_finrank_eq_two_of_faithful_of_det_eq_one
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Nontrivial G]
    (V : FDRep k G) (hdim : Module.finrank k V = 2) (hfaithful : Function.Injective V.ρ)
    (hdet : ∀ g : G, LinearMap.det (V.ρ g) = 1) (X : FDRep k G) [Simple X] :
    Module.finrank k (X ⟶ V ⊗ X) = 0 := by
  by_cases hV : Simple V
  · have := FDRep.isIrreducible_of_simple V; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g₀, hg₀⟩ := exists_prime_orderOf_dvd_card' 2 (hdim ▸ FDRep.finrank_dvd_card V)
    have hg₀_ne : g₀ ≠ 1 := fun h1 ↦ by simp [h1] at hg₀
    have hg₀_sq : V.ρ g₀ * V.ρ g₀ = 1 := by
      rw [← map_mul, ← sq, ← hg₀, pow_orderOf_eq_one, map_one]
    have hVg₀ : V.ρ g₀ = -1 :=
      (LinearMap.eq_one_or_eq_neg_one_of_mul_self_eq_one_of_det_eq_one two_ne_zero hdim hg₀_sq
        (hdet g₀)).resolve_left fun h1 ↦ hg₀_ne (hfaithful (h1.trans (map_one V.ρ).symm))
    have hcomm (h : G) : g₀ * h = h * g₀ := hfaithful <| by
      rw [map_mul, map_mul, hVg₀, neg_one_mul, mul_neg_one]
    have hev : ¬ Module.End.HasEigenvalue (V.ρ g₀) 1 := fun hev ↦ by
      obtain ⟨v, hv, hv0⟩ := hev.exists_hasEigenvector
      have hv_fix : V.ρ g₀ v = v := by simpa using Module.End.mem_eigenspace_iff.mp hv
      rw [hVg₀, LinearMap.neg_apply, Module.End.one_eq_id, LinearMap.id_apply,
        neg_eq_iff_add_eq_zero, ← two_smul k v] at hv_fix
      exact hv0 ((smul_eq_zero.mp hv_fix).resolve_left two_ne_zero)
    exact finrank_hom_tensor_self_eq_zero_of_central_of_not_hasEigenvalue_one hcomm hev X
  · have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨W, W', hWW', hW1, hW'1⟩ :=
      _root_.Representation.exists_isCompl_finrank_eq_one_of_not_isIrreducible hdim
        (mt (FDRep.simple_iff_isIrreducible V).mpr hV)
    obtain ⟨g₀, hcomm, hev⟩ := (_root_.Subrepresentation.equivProdOfIsCompl
      hWW').exists_central_not_hasEigenvalue_one_of_prod_finrank_eq_one hW1 hW'1 hfaithful hdet
    exact finrank_hom_tensor_self_eq_zero_of_central_of_not_hasEigenvalue_one hcomm hev X

/-- **Diagonal vanishing of the McKay matrix** for a faithful two-dimensional representation of
determinant `1` of a nontrivial finite group over an algebraically closed field of characteristic
zero. -/
theorem mckayMatrix_apply_self_eq_zero_of_finrank_eq_two_of_faithful_of_det_eq_one [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] [Nontrivial G] {V : FDRep k G}
    (hdim : Module.finrank k V = 2) (hfaithful : Function.Injective V.ρ)
    (hdet : ∀ g : G, LinearMap.det (V.ρ g) = 1) (c : SimpleFDRepClasses k G) :
    mckayMatrix V c c = 0 := by
  induction c using SimpleFDRepClasses.ind with | h X hX =>
    rw [mckayMatrix_mk_mk]
    exact FDRep.finrank_hom_tensor_self_eq_zero_of_finrank_eq_two_of_faithful_of_det_eq_one
      V hdim hfaithful hdet X

section Semisimple

variable [IsAlgClosed k] [Group G] [Invertible (Nat.card G : k)]

/-- For a group `G` over an algebraically closed field `k` in which `|G|` is invertible, the
column sum of `mckayMatrix V` against the irreducible dimensions is
`∑ c₁, mckayMatrix V c₁ c₂ * c₁.finrank = dim V * c₂.finrank`. -/
theorem sum_mckayMatrix_mul_finrank_left [Fintype (SimpleFDRepClasses k G)] (V : FDRep k G)
    (c₂ : SimpleFDRepClasses k G) :
    ∑ c₁ : SimpleFDRepClasses k G, mckayMatrix V c₁ c₂ * c₁.finrank =
      Module.finrank k V * c₂.finrank := by
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero _⟩
  induction c₂ using SimpleFDRepClasses.ind with | h Y hY =>
    simp_rw [mckayMatrix_apply_mk, SimpleFDRepClasses.finrank_mk]
    rw [← FDRep.finrank_eq_sum_finrankHom_mul_finrank (V ⊗ Y), FDRep.finrank_tensor]

/-- Left multiplication of `mckayMatrix V` by the vector of simple dimensions scales it by
`Module.finrank k V`. -/
@[simp]
theorem finrank_vecMul_mckayMatrix [Fintype (SimpleFDRepClasses k G)] (V : FDRep k G) :
    SimpleFDRepClasses.finrank ᵥ* mckayMatrix V =
      Module.finrank k V • SimpleFDRepClasses.finrank := by
  ext c₂; simpa [Matrix.vecMul, dotProduct, mul_comm, Pi.smul_apply, smul_eq_mul] using
    sum_mckayMatrix_mul_finrank_left V c₂

/-- **Dimension eigenvector equation `M *ᵥ δ = (dim V) • δ`** (equivalently, the integer cast
`Nat.cast ∘ δ` is a null vector of `(dim V) • 1 - M.map Nat.cast`). Over an algebraically closed
field `k` in which `|G|` is invertible,
`∑ c₂, mckayMatrix V c₁ c₂ * c₂.finrank = dim V * c₁.finrank`. -/
theorem sum_mckayMatrix_mul_finrank [Fintype (SimpleFDRepClasses k G)] (V : FDRep k G)
    (c₁ : SimpleFDRepClasses k G) :
    ∑ c₂ : SimpleFDRepClasses k G, mckayMatrix V c₁ c₂ * c₂.finrank =
      Module.finrank k V * c₁.finrank := by
  simp_rw [← Matrix.transpose_apply (mckayMatrix V) _ c₁, transpose_mckayMatrix]
  rw [sum_mckayMatrix_mul_finrank_left (ᘁV : FDRep k G) c₁, FDRep.finrank_leftDual]

/-- **Dimension eigenvector equation `M *ᵥ δ = (dim V) • δ`** on `SimpleFDRepClasses.finrank`. -/
@[simp]
theorem mckayMatrix_mulVec_finrank [Fintype (SimpleFDRepClasses k G)] (V : FDRep k G) :
    mckayMatrix V *ᵥ SimpleFDRepClasses.finrank =
      Module.finrank k V • SimpleFDRepClasses.finrank := by
  ext c₁; simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
    sum_mckayMatrix_mul_finrank V c₁

/-- **Multiplicativity on tensor products for the McKay matrix** over an algebraically closed field
`k` in which `|G|` is invertible. -/
@[simp]
theorem mckayMatrix_tensor [Fintype (SimpleFDRepClasses k G)] (V W : FDRep k G) :
    mckayMatrix (V ⊗ W) = mckayMatrix V * mckayMatrix W := by
  classical
  let _ : Fintype (SimpleClasses (FDRep k G)) :=
    Fintype.ofEquiv _ (SimpleFDRepClasses.equivSimpleClasses k G)
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero _⟩
  let e := SimpleFDRepClasses.equivSimpleClasses k G
  have hre :
      Matrix.reindex e e ((mckayMatrix (V ⊗ W)).map (Nat.cast : ℕ → ℤ)) =
        Matrix.reindex e e ((mckayMatrix V * mckayMatrix W).map (Nat.cast : ℕ → ℤ)) := by
    rw [reindex_mckayMatrix_map_natCast_eq_leftMulMatrix (V ⊗ W), ← SplitK0.of_mul_of, map_mul,
      ← reindex_mckayMatrix_map_natCast_eq_leftMulMatrix V,
      ← reindex_mckayMatrix_map_natCast_eq_leftMulMatrix W]
    simp only [e, ← Nat.coe_castRingHom, Matrix.map_mul, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv]
  ext c₁ c₂
  have h := congr_fun (congr_fun hre (e c₁)) (e c₂)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply,
    Matrix.map_apply] at h
  exact Nat.cast_injective h

/-- **The McKay matrix of a tensor power is the corresponding power of the McKay matrix** over an
algebraically closed field `k` in which `|G|` is invertible. -/
@[simp]
theorem mckayMatrix_tensorPower [Fintype (SimpleFDRepClasses k G)]
    [DecidableEq (SimpleFDRepClasses k G)] (V : FDRep k G) (n : ℕ) :
    mckayMatrix (V.tensorPower n) = mckayMatrix V ^ n := by
  induction n with
  | zero => rw [pow_zero, mckayMatrix_congr V.tensorPowerZeroIsoTensorUnit, mckayMatrix_tensorUnit]
  | succ n ih => rw [pow_succ', mckayMatrix_congr (V.tensorPowerSuccIso n), mckayMatrix_tensor, ih]

end Semisimple

/-- **Reachability to the trivial class in the McKay graph.** For a finite group `G` and a
faithful representation `V : FDRep ℂ G`, every simple isomorphism class reaches
`SimpleFDRepClasses.trivial ℂ G` along distinct positive entries of `mckayMatrix V`. -/
theorem reflTransGen_mckayMatrix_trivial {G : Type u} [Group G] [Finite G] (V : FDRep ℂ G)
    (hfaithful : Function.Injective V.ρ) (c : SimpleFDRepClasses ℂ G) :
    Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ 0 < mckayMatrix V x y)
      c (SimpleFDRepClasses.trivial ℂ G) := by
  classical
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ := Fintype.ofFinite (SimpleFDRepClasses ℂ G)
  obtain ⟨n, -, hn⟩ : ∃ n < V.characterValueCount, 0 < c.finrankHom (V.tensorPower n) := by
    induction c using SimpleFDRepClasses.ind with | h X hX =>
      simp_rw [SimpleFDRepClasses.finrankHom_mk]
      exact FDRep.exists_pos_finrank_hom_tensorPower V X hfaithful
        (FDRep.isIrreducible_of_simple X).finrank_pos
  rw [← mckayMatrix_apply_trivial, mckayMatrix_tensorPower] at hn
  let A : Matrix (SimpleFDRepClasses ℂ G) (SimpleFDRepClasses ℂ G) ℤ :=
    (mckayMatrix V).map (Nat.castRingHom ℤ)
  have hA_pow : 0 < (A ^ n) c (SimpleFDRepClasses.trivial ℂ G) := by
    dsimp only [A]
    rw [← Matrix.map_pow, Matrix.map_apply]
    exact Int.natCast_pos.mpr hn
  let _ : Quiver (SimpleFDRepClasses ℂ G) := Matrix.toQuiver A
  obtain ⟨⟨p, _⟩⟩ :=
    (Matrix.pow_apply_pos_iff_nonempty_path (fun i j ↦ Int.natCast_nonneg _) n c
      (SimpleFDRepClasses.trivial ℂ G)).mp hA_pow
  have hreach : Relation.ReflTransGen (fun x y ↦ Nonempty (x ⟶ y))
      c (SimpleFDRepClasses.trivial ℂ G) := Quiver.reachable_iff_reflTransGen.mp ⟨p⟩
  exact Matrix.leadsTo_iff.mp <| (Matrix.leadsTo_iff_reflTransGen_pos (B := mckayMatrix V)).mpr <|
    Relation.ReflTransGen.mono (fun _ _ ⟨hxy⟩ ↦ Int.natCast_pos.mp hxy.down) _ _ hreach

end McKayMatrix

end FDRep
