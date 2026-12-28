/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Embedding.Extend
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import TauCeti.LinearAlgebra.LinearMap.Ker
public import TauCeti.RingTheory.KoszulComplex.Basic

/-!
# The Koszul complex in nonpositive cochain degrees

For a linear functional over a commutative ring, `koszulComplex.cochain` places the supplied
chain complex in degrees `-q`. In rank one the first differential is multiplication by the
given element. The cohomology in degrees `-1` and `0` is its kernel and cokernel, respectively.
Both are isomorphic to the ring for the zero element.

The regrading allows constructions with cohomological indexing to use the Koszul complex
without changing its differential.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape

namespace TauCeti.koszulComplex

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable (φ : Module.Dual R M)

/-- The Koszul complex placed in nonpositive cochain degrees. -/
def cochain : CochainComplex (ModuleCat R) ℤ :=
  (koszulComplex φ).extend embeddingDownNat

/-- The cochain complex is the extension by zero along `q ↦ -q`. -/
lemma cochain_def : cochain φ = (koszulComplex φ).extend embeddingDownNat := (rfl)

/-- No positive cochain degree contributes a term. -/
instance isStrictlyLE_cochain : (cochain φ).IsStrictlyLE 0 := by
  rw [cochain_def]
  infer_instance

/-- The term in degree `-q` identifies with the exterior power of degree `q`. -/
def cochainXIso (q : ℕ) :
    (cochain φ).X (-(q : ℤ)) ≅ (koszulComplex φ).X q :=
  (koszulComplex φ).extendXIso embeddingDownNat rfl

/-- The term comparison is the extension isomorphism transported along the cochain identity. -/
lemma cochainXIso_def (q : ℕ) :
    cochainXIso φ q =
      eqToIso (congrArg (fun K ↦ K.X (-(q : ℤ))) (cochain_def φ)) ≪≫
        (koszulComplex φ).extendXIso embeddingDownNat rfl := by
  -- Unfold the cochain term so both endpoints of the transport are syntactically identical.
  change _ = eqToIso (rfl : ((koszulComplex φ).extend embeddingDownNat).X (-(q : ℤ)) = _) ≪≫
    (koszulComplex φ).extendXIso embeddingDownNat rfl
  simp only [eqToIso_refl, Iso.refl_trans, cochainXIso]

/-- The comparison at degree zero, with the index in normal form for the differential
from degree `-1`. -/
def cochainXIsoZero : (cochain φ).X (0 : ℤ) ≅ (koszulComplex φ).X 0 :=
  (koszulComplex φ).extendXIso embeddingDownNat rfl

/-- The normalized comparison agrees with the comparison at natural degree zero. -/
-- Keep the literal target index in differential simp rules.
lemma cochainXIsoZero_eq : cochainXIsoZero φ = cochainXIso φ 0 := (rfl)

/-- The differential in cochain degree `-(q+1)` is the supplied Koszul differential. -/
theorem cochain_d (q : ℕ) :
    (cochain φ).d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)) =
      (cochainXIso φ (q + 1)).hom ≫ (koszulComplex φ).d (q + 1) q ≫
        (cochainXIso φ q).inv := by
  exact (koszulComplex φ).extend_d_eq embeddingDownNat rfl rfl

/-- Cohomology in degree `-q` agrees with the original homology in degree `q`. -/
def cochainHomologyIso (q : ℕ) :
    (cochain φ).homology (-(q : ℤ)) ≅ (koszulComplex φ).homology q :=
  (koszulComplex φ).extendHomologyIso embeddingDownNat rfl

/-- Cycles in degree `-q` correspond to cycles in chain degree `q`. -/
def cochainCyclesIso (q : ℕ) :
    (cochain φ).cycles (-(q : ℤ)) ≅ (koszulComplex φ).cycles q :=
  (koszulComplex φ).extendCyclesIso embeddingDownNat rfl

/-- Passing to the homology class commutes with the identification of cycles. -/
@[reassoc (attr := simp)]
lemma homologyπ_cochainHomologyIso_hom (q : ℕ) :
    (cochain φ).homologyπ (-(q : ℤ)) ≫ (cochainHomologyIso φ q).hom =
      (cochainCyclesIso φ q).hom ≫ (koszulComplex φ).homologyπ q :=
  (koszulComplex φ).homologyπ_extendHomologyIso_hom embeddingDownNat rfl

/-- The cycle comparison is induced by the identification of terms. -/
@[reassoc (attr := simp)]
lemma cochainCyclesIso_hom_iCycles (q : ℕ) :
    (cochainCyclesIso φ q).hom ≫ (koszulComplex φ).iCycles q =
      (cochain φ).iCycles (-(q : ℤ)) ≫ (cochainXIso φ q).hom :=
  (koszulComplex φ).extendCyclesIso_hom_iCycles embeddingDownNat rfl

/-- A spanning family of size `r` bounds the Koszul complex below by `-r`. -/
theorem isStrictlyGE_cochain_of_span_eq_top {ι : Type*} [Finite ι] (g : ι → M)
    (hg : Submodule.span R (Set.range g) = ⊤) :
    (cochain φ).IsStrictlyGE (-(Nat.card ι : ℤ)) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  obtain ⟨q, hq⟩ : ∃ q : ℕ, i = -(q : ℤ) := ⟨(-i).toNat, by omega⟩
  subst i
  refine IsZero.of_iso ?_ (cochainXIso φ q)
  rw [koszulComplex_X]
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hg q (by omega)

/-- A rank-one Koszul complex has no terms below degree `-1`. -/
instance isStrictlyGE_cochain_toSpanSingleton (a : R) :
    (cochain (LinearMap.toSpanSingleton R R a)).IsStrictlyGE (-1) := by
  simpa using isStrictlyGE_cochain_of_span_eq_top (LinearMap.toSpanSingleton R R a)
    (fun _ : Unit ↦ (1 : R)) (by simp)

/-- In exterior-power coordinates the differential from degree `-1` is the functional. -/
@[simp]
theorem cochain_d_neg_one_apply (x : (cochain φ).X (-1)) :
    exteriorPower.zeroEquiv R M
      ((cochainXIsoZero φ).hom.hom (((cochain φ).d (-1) 0).hom x)) =
      φ (exteriorPower.oneEquiv R M ((cochainXIso φ 1).hom.hom x)) := by
  have hx := HomologicalComplex.extend_d_comp_extendXIso_hom_apply embeddingDownNat
    (koszulComplex φ) (i := 1) (j := 0) rfl rfl x
  exact (congrArg (exteriorPower.zeroEquiv R M) hx).trans
    ((congrArg (exteriorPower.zeroEquiv R M) (koszulComplex_d_apply φ 0 _)).trans
      (zeroEquiv_koszulDifferential_zero φ _))

/-- The first differential in exterior-power coordinates is multiplication by `a`. -/
-- The general simp rule followed by LinearMap.toSpanSingleton_apply already proves this.
theorem cochain_d_neg_one_toSpanSingleton_apply (a : R)
    (x : (cochain (LinearMap.toSpanSingleton R R a)).X (-1)) :
    exteriorPower.zeroEquiv R R
      ((cochainXIsoZero (LinearMap.toSpanSingleton R R a)).hom.hom
        (((cochain (LinearMap.toSpanSingleton R R a)).d (-1) 0).hom x)) =
      exteriorPower.oneEquiv R R
        ((cochainXIso (LinearMap.toSpanSingleton R R a) 1).hom.hom x) * a := by
  exact cochain_d_neg_one_apply (LinearMap.toSpanSingleton R R a) x

/-- In degree `-1` the cohomology is the kernel of multiplication by `a`. -/
def cochainHomologyNegOneEquivKer (a : R) :
    (cochain (LinearMap.toSpanSingleton R R a)).homology (-1) ≃ₗ[R]
      LinearMap.ker (LinearMap.toSpanSingleton R R a) := by
  let φ := LinearMap.toSpanSingleton R R a
  let K := cochain φ
  let e := (cochainXIso φ 1).toLinearEquiv.trans (exteriorPower.oneEquiv R R)
  let e' := (cochainXIso φ 0).toLinearEquiv.trans (exteriorPower.zeroEquiv R R)
  refine K.homologyEquivOfIncomingDEqZero (i := -2) (j := -1) (k := 0)
    (by simp) (by simp) e ?_ ?_
  · exact (CochainComplex.isZero_of_isStrictlyGE K (-1) (-2) (by decide)).eq_of_src _ _
  · refine LinearMap.map_ker_eq_ker_of_comp_eq _ e.surjective e'.injective ?_
    ext x
    exact (cochain_d_neg_one_toSpanSingleton_apply a x).symm

/-- Degree-zero cohomology is the quotient by the image of the functional. -/
def cochainHomologyZeroEquiv :
    (cochain φ).homology 0 ≃ₗ[R] R ⧸ LinearMap.range φ :=
  (cochainHomologyIso φ 0).toLinearEquiv.trans (homologyZeroEquiv φ)

/-- In degree zero the cohomology is the quotient by the principal ideal generated by `a`. -/
def cochainHomologyZeroEquivSpan (a : R) :
    (cochain (LinearMap.toSpanSingleton R R a)).homology 0 ≃ₗ[R] R ⧸ Ideal.span {a} :=
  (cochainHomologyZeroEquiv _).trans <|
    Submodule.quotEquivOfEq _ _ (LinearMap.range_toSpanSingleton a)

/-- For the zero element the cohomology in degree `-1` is the ring itself. -/
def cochainHomologyNegOneZeroEquiv :
    (cochain (LinearMap.toSpanSingleton R R 0)).homology (-1) ≃ₗ[R] R :=
  (cochainHomologyNegOneEquivKer 0).trans <|
    LinearEquiv.ofTop _ (by simp)

/-- For the zero element the cohomology in degree zero is the ring itself. -/
def cochainHomologyZeroZeroEquiv :
    (cochain (LinearMap.toSpanSingleton R R 0)).homology 0 ≃ₗ[R] R :=
  (cochainHomologyZeroEquivSpan 0).trans <|
    Submodule.quotEquivOfEqBot _ (by simp)

/-- A degree `-1` cycle represents its coordinate in the kernel of multiplication. -/
@[simp]
lemma cochainHomologyNegOneEquivKer_apply (a : R)
    (x : (cochain (LinearMap.toSpanSingleton R R a)).cycles (-1)) :
    (cochainHomologyNegOneEquivKer a
      (((cochain (LinearMap.toSpanSingleton R R a)).homologyπ (-1)).hom x) : R) =
      exteriorPower.oneEquiv R R ((cochainXIso (LinearMap.toSpanSingleton R R a) 1).hom.hom
        (((cochain (LinearMap.toSpanSingleton R R a)).iCycles (-1)).hom x)) := by
  unfold cochainHomologyNegOneEquivKer
  rw [HomologicalComplex.coe_homologyEquivOfIncomingDEqZero_homologyπ]
  rfl

/-- A degree-zero class maps to its coordinate modulo the image of the functional. -/
@[simp]
lemma cochainHomologyZeroEquiv_apply (x : (cochain φ).cycles 0) :
    cochainHomologyZeroEquiv φ (((cochain φ).homologyπ 0).hom x) =
      Ideal.Quotient.mk _ (exteriorPower.zeroEquiv R M
        ((cochainXIso φ 0).hom.hom (((cochain φ).iCycles 0).hom x))) := by
  let K := koszulComplex φ
  have hp : (cochain φ).homologyπ 0 ≫ (cochainHomologyIso φ 0).hom =
      (cochainCyclesIso φ 0).hom ≫ K.homologyπ 0 := homologyπ_cochainHomologyIso_hom φ 0
  have hi : (cochainCyclesIso φ 0).hom ≫ K.iCycles 0 =
      (cochain φ).iCycles 0 ≫ (cochainXIso φ 0).hom := cochainCyclesIso_hom_iCycles φ 0
  have h : (cochain φ).homologyπ 0 ≫ (cochainHomologyIso φ 0).hom =
      (cochain φ).iCycles 0 ≫ (cochainXIso φ 0).hom ≫ K.pOpcycles 0 ≫ K.isoHomologyι₀.inv := by
    rw [hp, ChainComplex.homologyπ_zero_eq_iCycles_comp_pOpcycles_comp_isoHomologyι₀_inv,
      reassoc_of% hi]
  have hx : (cochainHomologyIso φ 0).hom.hom (((cochain φ).homologyπ 0).hom x) =
      K.isoHomologyι₀.inv.hom ((K.pOpcycles 0).hom
        ((cochainXIso φ 0).hom.hom (((cochain φ).iCycles 0).hom x))) := congr(($h).hom x)
  rw [cochainHomologyZeroEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
  dsimp only [K] at hx
  rw [hx]
  exact homologyZeroEquiv_apply φ
    ((cochainXIso φ 0).hom.hom (((cochain φ).iCycles 0).hom x))

/-- A degree-zero cycle represents the residue class of its scalar coordinate. -/
@[simp]
lemma cochainHomologyZeroEquivSpan_apply (a : R)
    (x : (cochain (LinearMap.toSpanSingleton R R a)).cycles 0) :
    cochainHomologyZeroEquivSpan a
      (((cochain (LinearMap.toSpanSingleton R R a)).homologyπ 0).hom x) =
      Ideal.Quotient.mk _ (exteriorPower.zeroEquiv R R
        ((cochainXIso (LinearMap.toSpanSingleton R R a) 0).hom.hom
          (((cochain (LinearMap.toSpanSingleton R R a)).iCycles 0).hom x))) := by
  rw [cochainHomologyZeroEquivSpan, LinearEquiv.trans_apply, cochainHomologyZeroEquiv_apply]
  rfl

/-- At the zero element the degree `-1` class is the coordinate of the cycle. -/
@[simp]
lemma cochainHomologyNegOneZeroEquiv_apply
    (x : (cochain (LinearMap.toSpanSingleton R R 0)).cycles (-1)) :
    cochainHomologyNegOneZeroEquiv
      (((cochain (LinearMap.toSpanSingleton R R 0)).homologyπ (-1)).hom x) =
      exteriorPower.oneEquiv R R ((cochainXIso (LinearMap.toSpanSingleton R R 0) 1).hom.hom
        (((cochain (LinearMap.toSpanSingleton R R 0)).iCycles (-1)).hom x)) :=
  cochainHomologyNegOneEquivKer_apply 0 x

/-- At the zero element the degree-zero class is the scalar coordinate of the cycle. -/
@[simp]
lemma cochainHomologyZeroZeroEquiv_apply
    (x : (cochain (LinearMap.toSpanSingleton R R 0)).cycles 0) :
    cochainHomologyZeroZeroEquiv
      (((cochain (LinearMap.toSpanSingleton R R 0)).homologyπ 0).hom x) =
      exteriorPower.zeroEquiv R R ((cochainXIso (LinearMap.toSpanSingleton R R 0) 0).hom.hom
        (((cochain (LinearMap.toSpanSingleton R R 0)).iCycles 0).hom x)) := by
  rw [cochainHomologyZeroZeroEquiv, LinearEquiv.trans_apply, cochainHomologyZeroEquivSpan_apply]
  -- The quotient by the zero ideal evaluates the representative itself.
  rfl

end TauCeti.koszulComplex
