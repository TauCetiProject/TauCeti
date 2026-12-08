/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Finite
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Irreducible

/-!
# The projective Weil action on the finite Schrödinger model

An isometry of the alternating form of a perfect pairing acts on the half-form Heisenberg
group by fixing the coefficient and acting on the vector coordinate. The Schrödinger
representation and its twist have the same character, so this action is implemented by an
invertible operator. Schur's lemma makes the operator unique up to a unit scalar. The
products of the operators give the scalar factor set, with associativity yielding the
cocycle identity. The standard model on `X × X*` uses the perfect pairing `Module.Dual.eval`.

Every operator implementing an isometry commutes with parity. Conjugating parity by such an
operator still implements negation, and its trace is one. This fixes the scalar in the Schur
comparison and allows the projective action to be restricted to the even functions.

## References

* M. Neuhauser, *An explicit construction of the metaplectic representation over a finite field*,
  J. Lie Theory 12 (2002), 15–30, §4.

The construction uses `LinearMap.character_schroedinger_eq_ite` to identify the twists,
`Representation.IsIrreducible.exists_unit_smul_of_intertwines` to compare their operators,
and `TauCeti.IsProjectiveRep.of_map_one_mul_apply` to obtain the factor-set identities.
-/

public section

open Module Multiplicative Representation TauCeti

attribute [local instance] trivialMulDistribMulAction

namespace TauCeti

/-- Parity on the Schrödinger space of functions, sending `f` to `z ↦ f(-z)`. -/
def schroedingerParity (K X : Type*) [CommSemiring K] [InvolutiveNeg X] :
    (X → K) ≃ₗ[K] (X → K) :=
  LinearEquiv.funCongrLeft K K (Equiv.neg X)

/-- Parity evaluates the original function at the negative argument. -/
@[simp]
theorem schroedingerParity_apply {K X : Type*} [CommSemiring K] [InvolutiveNeg X]
    (f : X → K) (z : X) : schroedingerParity K X f z = f (-z) := (rfl)

/-- Applying parity twice gives the identity operator. -/
@[simp]
theorem schroedingerParity_mul_self {K X : Type*} [CommSemiring K] [InvolutiveNeg X] :
    schroedingerParity K X * schroedingerParity K X = 1 := by
  ext f x
  simp [mul_apply_eq_comp]

/-- Parity on functions on a finite module with `2` invertible in its scalar semiring has trace one,
since the only fixed point of negation is zero. -/
theorem trace_schroedingerParity {k K X : Type*} [Semiring k] [CommSemiring K]
    [AddCommGroup X] [Module k X] [Invertible (2 : k)] [Finite X] :
    LinearMap.trace K (X → K) (schroedingerParity K X : (X → K) →ₗ[K] X → K) = 1 := by
  classical
  let := Fintype.ofFinite X
  have htrace := LinearMap.trace_eq_natCard_of_apply_basis_eq (Pi.basisFun K X)
    (f := (schroedingerParity K X).toLinearMap) (π := fun z : X ↦ -z) (by
      intro z
      ext x
      simp [Pi.single_apply, neg_eq_iff_eq_neg])
  have hfix : ∀ z : X, -z = z → z = 0 := by
    intro z hz
    have hzero : (2 : k) • z = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact hz
    simpa [smul_smul] using congrArg (fun v : X ↦ ⅟(2 : k) • v) hzero
  let : Unique {z : X // -z = z} :=
    ⟨⟨0, neg_zero⟩, fun z ↦ Subtype.ext (hfix z z.property)⟩
  simpa using htrace

end TauCeti

namespace LinearMap

open BilinForm

variable {k X Y K : Type*}

section Covariance

variable [CommRing k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [Invertible (2 : k)] [CommSemiring K] (B : X →ₗ[k] Y →ₗ[k] k) (ψ : AddChar k K)

local notation "ω" => (B.polarizedForm - B.polarizedForm.flip)
local notation "H" => FactorSet.Extension (BilinMap.bilinearFactorSet (⅟(2 : k) • ω))
local notation "Sp" => isometryGroup ω
local notation "π" => B.schroedinger ψ K

/-- An operator satisfying Egorov covariance for the isometry `g`: it carries the
Schrödinger action at `(t, v)` to the action at `(t, g v)`. -/
def IsWeilIntertwiner (g : Sp) (U : (X → K) ≃ₗ[K] (X → K)) : Prop :=
  ∀ (h : H) (f : X → K),
    U (π h f) = π ⟨h.left, ofAdd (g.val h.right.toAdd)⟩ (U f)

/-- The pointwise Egorov equation characterizes the Weil intertwiners. -/
theorem isWeilIntertwiner_iff (g : Sp) (U : (X → K) ≃ₗ[K] (X → K)) :
    B.IsWeilIntertwiner ψ g U ↔ ∀ (h : H) (f : X → K),
      U (π h f) = π ⟨h.left, ofAdd (g.val h.right.toAdd)⟩ (U f) := (Iff.rfl)

variable {B ψ}

/-- Parity is a Weil intertwiner for negation on the polarized space. -/
theorem isWeilIntertwiner_schroedingerParity :
    B.IsWeilIntertwiner ψ ⟨LinearEquiv.neg k, (ω).neg_mem_isometryGroup⟩
      (schroedingerParity K X) := by
  rw [isWeilIntertwiner_iff]
  intro h f
  funext z
  simp [add_comm]

/-- The isometry action on the half-form presentation used by `LinearMap.schroedinger`. -/
private def schroedingerTwist : Sp →* MulAut H :=
  (isometryGroupToMulAut (⅟(2 : k) • ω)).comp
    (Subgroup.inclusion ((ω).isometryGroup_le_isometryGroup_smul (⅟(2 : k))))

private theorem isWeilIntertwiner_iff_twist (g : Sp) (U : (X → K) ≃ₗ[K] (X → K)) :
    B.IsWeilIntertwiner ψ g U ↔
      ∀ (h : H) (f : X → K), U (π h f) = π (schroedingerTwist (B := B) g h) (U f) := by
  simp [isWeilIntertwiner_iff, schroedingerTwist, isometryGroupToMulAut_apply]

/-- The identity operator implements the identity isometry. -/
@[simp]
theorem isWeilIntertwiner_one :
    B.IsWeilIntertwiner ψ (1 : Sp) (1 : (X → K) ≃ₗ[K] (X → K)) := by
  simp [isWeilIntertwiner_iff_twist]

/-- Composing Weil intertwiners implements the product of the corresponding isometries. -/
theorem IsWeilIntertwiner.mul {g g' : Sp} {U V : (X → K) ≃ₗ[K] (X → K)}
    (hU : B.IsWeilIntertwiner ψ g U) (hV : B.IsWeilIntertwiner ψ g' V) :
    B.IsWeilIntertwiner ψ (g * g') (U * V) := by
  rw [isWeilIntertwiner_iff_twist] at hU hV ⊢
  intro h f
  simpa only [mul_apply_eq_comp, map_mul, MulAut.mul_apply] using
    (congrArg U (hV h f)).trans (hU _ _)

/-- Rescaling a Weil intertwiner by a unit preserves its Egorov covariance. -/
theorem IsWeilIntertwiner.trans_smulOfUnit {g : Sp} {U : (X → K) ≃ₗ[K] (X → K)}
    (hU : B.IsWeilIntertwiner ψ g U) (c : Kˣ) :
    B.IsWeilIntertwiner ψ g (U.trans (LinearEquiv.smulOfUnit c)) := by
  rw [isWeilIntertwiner_iff] at hU ⊢
  intro h f
  simp [hU]

end Covariance

section Finite

variable [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [Invertible (2 : k)] [Field K] [CharZero K] [Finite X] [Finite k]
  {B : X →ₗ[k] Y →ₗ[k] k} {ψ : AddChar k K}

local notation "ω" => (B.polarizedForm - B.polarizedForm.flip)
local notation "Sp" => isometryGroup ω
local notation "π" => B.schroedinger ψ K

/-- Every isometry of the alternating form of a right-separating pairing has a Weil intertwiner
for a nontrivial additive character. -/
theorem exists_isWeilIntertwiner (hsep : B.SeparatingRight) (hψ : ψ ≠ 1) (g : Sp) :
    ∃ U, B.IsWeilIntertwiner ψ g U := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite k
  have hflip : Function.Injective B.flip :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hsep)
  have : Finite Y := Finite.of_injective (fun y x ↦ B x y)
    (fun _ _ h ↦ hflip (LinearMap.ext (congrFun h)))
  let a := schroedingerTwist (B := B) g
  -- The action fixes the coefficient and preserves whether the vector coordinate is zero.
  have hchar : (π).character = Representation.character ((π).comp a.toMonoidHom) := by
    funext h
    rw [Representation.character_comp]
    rw [Function.comp_apply, MulEquiv.coe_toMonoidHom, character_schroedinger_eq_ite B ψ hsep hψ,
      character_schroedinger_eq_ite B ψ hsep hψ]
    simp [a, schroedingerTwist, isometryGroupToMulAut_apply, ← toAdd_eq_zero]
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq _ _ hchar
  exact ⟨e.toLinearEquiv, (isWeilIntertwiner_iff_twist g _).mpr fun h f ↦
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' h) f⟩

variable [B.IsPerfPair] [IsAlgClosed K]

/-- Any two Weil intertwiners for the same isometry differ by a unique unit scalar. -/
theorem IsWeilIntertwiner.existsUnique_unit_smul (hψ : ψ ≠ 1)
    {g : Sp} {U V : (X → K) ≃ₗ[K] (X → K)}
    (hU : B.IsWeilIntertwiner ψ g U) (hV : B.IsWeilIntertwiner ψ g V) :
    ∃! c : Kˣ, ∀ f, U f = (c : K) • V f := by
  have := B.isIrreducible_schroedinger ψ hψ
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_unit_smul_of_intertwines
    (σ := (π).comp (schroedingerTwist (B := B) g).toMonoidHom) U V
    ((isWeilIntertwiner_iff_twist g U).mp hU) ((isWeilIntertwiner_iff_twist g V).mp hV)
  refine ⟨c, hc, fun d hd ↦ FaithfulSMul.eq_of_smul_eq_smul fun f : X → K ↦ ?_⟩
  obtain ⟨x, rfl⟩ := V.surjective f
  exact (hd x).symm.trans (hc x)

/-- A family of Weil intertwiners that sends the identity isometry to the identity operator is
projective with a unique normalized factor set. -/
theorem existsUnique_isProjectiveRep_of_isWeilIntertwiner (hψ : ψ ≠ 1)
    {U : Sp → (X → K) ≃ₗ[K] (X → K)} (hone : U 1 = 1)
    (hU : ∀ g, B.IsWeilIntertwiner ψ g (U g)) :
    ∃! c : Sp → Sp → Kˣ, TauCeti.IsProjectiveRep U c := by
  classical
  choose c hc using fun g g' ↦
    (((hU g).mul (hU g')).existsUnique_unit_smul hψ (hU (g * g'))).exists
  have hp : TauCeti.IsProjectiveRep U c :=
    TauCeti.IsProjectiveRep.of_map_one_mul_apply hone hc
  exact ⟨c, hp, fun _ h ↦ h.factorSet_eq hp⟩

/-- The finite Schrödinger representation has a projective Weil action implementing all
isometries of the alternating form of its perfect pairing. -/
theorem exists_projectiveWeil (hψ : ψ ≠ 1) :
    ∃ (U : Sp → (X → K) ≃ₗ[K] (X → K)) (c : Sp → Sp → Kˣ),
      TauCeti.IsProjectiveRep U c ∧ ∀ g, B.IsWeilIntertwiner ψ g (U g) := by
  classical
  choose U₀ hU₀ using
    exists_isWeilIntertwiner (inferInstance : B.IsPerfPair).separatingRight hψ
  let U (g : Sp) : (X → K) ≃ₗ[K] (X → K) := if g = 1 then 1 else U₀ g
  have hU (g : Sp) : B.IsWeilIntertwiner ψ g (U g) := by
    by_cases hg : g = 1
    · subst g
      simp [U]
    · simpa [U, hg] using hU₀ g
  obtain ⟨c, hc, -⟩ := existsUnique_isProjectiveRep_of_isWeilIntertwiner hψ (by simp [U]) hU
  exact ⟨U, c, hc, hU⟩

/-- Every Weil intertwiner commutes with parity, including any scalar rescaling of the
intertwiner. The trace of parity fixes the scalar comparing the two composites. -/
theorem IsWeilIntertwiner.commute_schroedingerParity (hψ : ψ ≠ 1)
    {g : Sp} {U : (X → K) ≃ₗ[K] (X → K)} (hU : B.IsWeilIntertwiner ψ g U) :
    Commute U (schroedingerParity K X) := by
  let R := schroedingerParity K X
  let n : Sp := ⟨LinearEquiv.neg k, (ω).neg_mem_isometryGroup⟩
  have hn : g * n = n * g := by
    apply Subtype.ext
    ext v <;> simp [n, mul_apply_eq_comp]
  have hR : B.IsWeilIntertwiner ψ n R := isWeilIntertwiner_schroedingerParity
  obtain ⟨c, hc, -⟩ := (hU.mul hR).existsUnique_unit_smul hψ (hn ▸ hR.mul hU)
  have hconj : U.conj (R : (X → K) →ₗ[K] X → K) = (c : K) • R.toLinearMap := by
    refine LinearMap.ext fun f ↦ ?_
    simpa only [LinearEquiv.conj_apply_apply, LinearMap.smul_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, mul_apply_eq_comp] using
      hc (U.symm f)
  have htrace := congrArg (LinearMap.trace K (X → K)) hconj
  have hc' : (c : K) = 1 := by
    simpa [R, trace_schroedingerParity (k := k)] using htrace.symm
  exact LinearEquiv.ext fun f ↦ by simpa [hc'] using hc f

end Finite

end LinearMap
