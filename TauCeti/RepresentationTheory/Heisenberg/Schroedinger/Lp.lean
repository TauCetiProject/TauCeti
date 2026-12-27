/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Basic

/-!
# The Schrödinger representation on `Lᵖ`

Let `B : X × Y → C` be a pairing, `ψ` a unitary character of `C` (`‖ψ c‖ = 1`) whose modulations
`u ↦ ψ (B u y)` are almost everywhere strongly measurable, and `μ` a translation-invariant measure
on `X`. The Schrödinger operators

`ρψ(t, (x, y)) φ (u) = ψ (t + B u y + ½ B x y) φ (u + x)`

of `LinearMap.schroedinger` send `Lᵖ` functions to `Lᵖ` functions and almost everywhere equal
functions to almost everywhere equal functions, so they descend to `Lᵖ(X, μ; V)`. This gives a
representation of the Heisenberg group on `Lᵖ(X, μ; V)` by isometries
(`LinearMap.schroedingerLp`, `LinearMap.norm_schroedingerLp_apply`). The representative of
`ρψ(h) f` is almost everywhere the translated and modulated representative of `f`
(`LinearMap.coeFn_schroedingerLp`), and on the class of an `Lᵖ` function the operator is the
pointwise one (`LinearMap.schroedingerLp_toLp`): the inclusion of any space of `Lᵖ` functions
stable under the pointwise operators, such as the Schwartz or Schwartz–Bruhat space, intertwines
the two actions. For `p = 2` and `V = ℂ` these are the operators of the Hilbert Schrödinger model
`L²(X)` of Weil and Kudla, acting by isometries; strong continuity is
`LinearMap.continuous_schroedingerLp_apply` in
`TauCeti/RepresentationTheory/Heisenberg/Schroedinger/Continuous.lean`. The same holds in the
polarized coordinates (`LinearMap.polarizedSchroedingerLp`).

## Main definitions

* `LinearMap.polarizedSchroedingerLp`: the polarized Schrödinger representation on `Lᵖ`.
* `LinearMap.schroedingerLp`: the Schrödinger representation on `Lᵖ`.

## Main results

* `LinearMap.memLp_schroedinger_apply`, `LinearMap.schroedinger_congr_ae`: the pointwise operators
  preserve `Lᵖ` and almost everywhere equality.
* `LinearMap.coeFn_schroedingerLp`, `LinearMap.schroedingerLp_toLp`: the operators on `Lᵖ` are
  the pointwise ones.
* `LinearMap.norm_schroedingerLp_apply`: they are isometries.
* `LinearMap.schroedingerLp_inl`: the centre acts by `ψ`.
* `LinearMap.polarizedSchroedingerLp_translation`,
  `LinearMap.coeFn_polarizedSchroedingerLp_modulation`,
  `LinearMap.polarizedSchroedingerLp_eq_smul`: each polarized operator is a scalar times a
  modulation of a translation.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I.§4.
* S. Kudla, *Notes on the local theta correspondence* (1996), I.2.
-/

public section

noncomputable section

open Multiplicative TauCeti MeasureTheory
open scoped ENNReal

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

variable {R X Y C : Type*} [CommSemiring R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup C] [Module R C] {B : X →ₗ[R] Y →ₗ[R] C}
  [MeasurableSpace X] [MeasurableAdd X]

section CongrAE

variable {k : Type*} [CommSemiring k] {ψ : AddChar C k} {V : Type*} [AddCommMonoid V]
  [Module k V] {μ : Measure X} [μ.IsAddRightInvariant]

/-- The polarized Schrödinger operators preserve almost everywhere equality. -/
theorem polarizedSchroedinger_congr_ae (h : B.polarizedForm.bilinearFactorSet.Extension)
    {φ φ' : X → V} (hφ : φ =ᵐ[μ] φ') :
    B.polarizedSchroedinger ψ V h φ =ᵐ[μ] B.polarizedSchroedinger ψ V h φ' := by
  filter_upwards [(measurePreserving_add_right μ h.right.toAdd.1).quasiMeasurePreserving.ae
    hφ] with u hu
  simp only [polarizedSchroedinger_apply, hu]

variable [Invertible (2 : R)] in
/-- The Schrödinger operators preserve almost everywhere equality. -/
theorem schroedinger_congr_ae
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    {φ φ' : X → V} (hφ : φ =ᵐ[μ] φ') :
    B.schroedinger ψ V h φ =ᵐ[μ] B.schroedinger ψ V h φ' := by
  rw [schroedinger_eq_polarizedSchroedinger]
  exact polarizedSchroedinger_congr_ae _ hφ

end CongrAE

variable {k : Type*} [NormedField k] {ψ : AddChar C k} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace k V] {μ : Measure X} [μ.IsAddRightInvariant] {p : ℝ≥0∞}

section Polarized

omit [MeasurableSpace X] [MeasurableAdd X] in
/-- The polarized Schrödinger operator of `h` evaluated at `u` is `ψ t ψ (B u y) φ (u + x)`. -/
private theorem polarizedSchroedinger_apply_eq (h : B.polarizedForm.bilinearFactorSet.Extension)
    (φ : X → V) :
    B.polarizedSchroedinger ψ V h φ = fun u ↦
      (ψ h.left.toAdd * ψ (B u h.right.toAdd.2)) • φ (u + h.right.toAdd.1) := by
  ext u
  rw [polarizedSchroedinger_apply, AddChar.map_add_eq_mul]

/-- If the modulations `u ↦ ψ (B u y)` are almost everywhere strongly measurable, the polarized
Schrödinger operators preserve almost everywhere strong measurability. -/
theorem aestronglyMeasurable_polarizedSchroedinger_apply
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : B.polarizedForm.bilinearFactorSet.Extension) {φ : X → V}
    (hφ : AEStronglyMeasurable φ μ) :
    AEStronglyMeasurable (B.polarizedSchroedinger ψ V h φ) μ := by
  rw [polarizedSchroedinger_apply_eq]
  exact ((hm _).const_mul _).smul
    (hφ.comp_measurePreserving (measurePreserving_add_right μ _))

/-- For a unitary `ψ` with almost everywhere strongly measurable modulations, the polarized
Schrödinger operators preserve `Lᵖ`. -/
theorem memLp_polarizedSchroedinger_apply (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : B.polarizedForm.bilinearFactorSet.Extension) {φ : X → V} (hφ : MemLp φ p μ) :
    MemLp (B.polarizedSchroedinger ψ V h φ) p μ :=
  (hφ.comp_measurePreserving (measurePreserving_add_right μ h.right.toAdd.1)).of_le
    (aestronglyMeasurable_polarizedSchroedinger_apply hm h hφ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦
      (norm_polarizedSchroedinger_apply hψ h φ u).le)

/-- The polarized Schrödinger operator of `h` on `Lᵖ`, as a function. -/
private def polarizedSchroedingerLpAux (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : B.polarizedForm.bilinearFactorSet.Extension) (f : Lp V p μ) : Lp V p μ :=
  (memLp_polarizedSchroedinger_apply hψ hm h (Lp.memLp f)).toLp _

private theorem coeFn_polarizedSchroedingerLpAux (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : B.polarizedForm.bilinearFactorSet.Extension) (f : Lp V p μ) :
    polarizedSchroedingerLpAux hψ hm h f =ᵐ[μ] B.polarizedSchroedinger ψ V h f :=
  MemLp.coeFn_toLp _

private theorem polarizedSchroedingerLpAux_one (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (f : Lp V p μ) :
    polarizedSchroedingerLpAux hψ hm 1 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_polarizedSchroedingerLpAux hψ hm 1 f] with u h1
  rw [h1, map_one, one_apply_eq_self]

private theorem polarizedSchroedingerLpAux_mul (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h h' : B.polarizedForm.bilinearFactorSet.Extension) (f : Lp V p μ) :
    polarizedSchroedingerLpAux hψ hm (h * h') f =
      polarizedSchroedingerLpAux hψ hm h (polarizedSchroedingerLpAux hψ hm h' f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_polarizedSchroedingerLpAux hψ hm (h * h') f,
    coeFn_polarizedSchroedingerLpAux hψ hm h (polarizedSchroedingerLpAux hψ hm h' f),
    polarizedSchroedinger_congr_ae (ψ := ψ) h
      (coeFn_polarizedSchroedingerLpAux hψ hm h' f)] with u h1 h2 h3
  rw [h1, map_mul]
  exact (h2.trans h3).symm

variable (B ψ V μ p) in
/-- **The polarized Schrödinger representation on `Lᵖ`.** For a unitary character `ψ` with
almost everywhere strongly measurable modulations `u ↦ ψ (B u y)` and a translation-invariant
measure `μ` on `X`, the operators `(t, (x, y)) φ (u) = ψ (t + B u y) φ (u + x)` act on
`Lᵖ(X, μ; V)`. -/
def polarizedSchroedingerLp (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) :
    Representation k B.polarizedForm.bilinearFactorSet.Extension (Lp V p μ) where
  toFun h :=
    { toFun := polarizedSchroedingerLpAux hψ hm h
      map_add' f g := by
        refine Lp.ext ?_
        filter_upwards [coeFn_polarizedSchroedingerLpAux hψ hm h (f + g),
          Lp.coeFn_add (polarizedSchroedingerLpAux hψ hm h f)
            (polarizedSchroedingerLpAux hψ hm h g),
          coeFn_polarizedSchroedingerLpAux hψ hm h f, coeFn_polarizedSchroedingerLpAux hψ hm h g,
          polarizedSchroedinger_congr_ae (ψ := ψ) h (Lp.coeFn_add f g)] with u h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, map_add, Pi.add_apply]
      map_smul' c f := by
        refine Lp.ext ?_
        filter_upwards [coeFn_polarizedSchroedingerLpAux hψ hm h (c • f),
          Lp.coeFn_smul c (polarizedSchroedingerLpAux hψ hm h f),
          coeFn_polarizedSchroedingerLpAux hψ hm h f,
          polarizedSchroedinger_congr_ae (ψ := ψ) h (Lp.coeFn_smul c f)] with u h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, map_smul, Pi.smul_apply] }
  map_one' := LinearMap.ext fun f ↦ polarizedSchroedingerLpAux_one hψ hm f
  map_mul' h h' := LinearMap.ext fun f ↦ polarizedSchroedingerLpAux_mul hψ hm h h' f

/-- The representative of the polarized Schrödinger operator of `h` on `f ∈ Lᵖ` is almost
everywhere the pointwise operator applied to the representative of `f`. -/
theorem coeFn_polarizedSchroedingerLp (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : B.polarizedForm.bilinearFactorSet.Extension) (f : Lp V p μ) :
    B.polarizedSchroedingerLp ψ V μ p hψ hm h f =ᵐ[μ] B.polarizedSchroedinger ψ V h f :=
  coeFn_polarizedSchroedingerLpAux hψ hm h f

/-- On the class of an `Lᵖ` function, the polarized Schrödinger operator on `Lᵖ` is the class of
the pointwise operator. -/
theorem polarizedSchroedingerLp_toLp (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : B.polarizedForm.bilinearFactorSet.Extension) {φ : X → V} (hφ : MemLp φ p μ) :
    B.polarizedSchroedingerLp ψ V μ p hψ hm h (hφ.toLp φ) =
      (memLp_polarizedSchroedinger_apply hψ hm h hφ).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_polarizedSchroedingerLp hψ hm h (hφ.toLp φ),
    polarizedSchroedinger_congr_ae (ψ := ψ) h hφ.coeFn_toLp,
    (memLp_polarizedSchroedinger_apply hψ hm h hφ).coeFn_toLp] with u h1 h2 h3
  rw [h1, h2, h3]

/-- **The polarized Schrödinger operators are isometries of `Lᵖ`.** -/
@[simp]
theorem norm_polarizedSchroedingerLp_apply (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : B.polarizedForm.bilinearFactorSet.Extension) (f : Lp V p μ) :
    ‖B.polarizedSchroedingerLp ψ V μ p hψ hm h f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_polarizedSchroedingerLp hψ hm h f),
    eLpNorm_congr_norm_ae
      (aestronglyMeasurable_polarizedSchroedinger_apply hm h (Lp.aestronglyMeasurable f))
      ((Lp.aestronglyMeasurable f).comp_measurePreserving (measurePreserving_add_right μ _))
      (Filter.Eventually.of_forall fun u ↦ norm_polarizedSchroedinger_apply hψ h f u),
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
      (measurePreserving_add_right μ _)]

/-- The centre of the Heisenberg group acts on `Lᵖ` by the character `ψ`. -/
@[simp]
theorem polarizedSchroedingerLp_inl (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (t : C) :
    B.polarizedSchroedingerLp ψ V μ p hψ hm (FactorSet.inl _ (ofAdd t)) =
      ψ t • LinearMap.id := by
  refine LinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_polarizedSchroedingerLp hψ hm (FactorSet.inl _ (ofAdd t)) f,
    Lp.coeFn_smul (ψ t) f] with u h1 h2
  simp [h1, h2]

/-- The translation `(0, (x, 0))` acts on `Lᵖ` by translation by `x`. -/
@[simp]
theorem polarizedSchroedingerLp_translation (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (x : X) (g : Lp V p μ) :
    B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (x, 0)⟩ g =
      Lp.compMeasurePreserving (· + x) (measurePreserving_add_right μ x) g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_polarizedSchroedingerLp hψ hm ⟨1, ofAdd (x, 0)⟩ g,
    Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right μ x)] with u h1 h2
  rw [h1, h2]
  simp

/-- The modulation `(0, (0, y))` acts on `Lᵖ` by multiplication by `u ↦ ψ (B u y)`. -/
theorem coeFn_polarizedSchroedingerLp_modulation (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (y : Y) (g : Lp V p μ) :
    B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (0, y)⟩ g =ᵐ[μ]
      fun u ↦ ψ (B u y) • g u := by
  filter_upwards [coeFn_polarizedSchroedingerLp hψ hm ⟨1, ofAdd (0, y)⟩ g] with u hu
  simp [hu]

/-- The operator of `(t, (x, y))` is `ψ t` times the modulation by `y` of the translate by `x`. -/
theorem polarizedSchroedingerLp_eq_smul (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : B.polarizedForm.bilinearFactorSet.Extension) (f : Lp V p μ) :
    B.polarizedSchroedingerLp ψ V μ p hψ hm h f =
      ψ h.left.toAdd • B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (0, h.right.toAdd.2)⟩
        (Lp.compMeasurePreserving (· + h.right.toAdd.1)
          (measurePreserving_add_right μ h.right.toAdd.1) f) := by
  rw [← polarizedSchroedingerLp_translation hψ hm]
  refine Lp.ext ?_
  filter_upwards [coeFn_polarizedSchroedingerLp hψ hm h f,
    Lp.coeFn_smul (ψ h.left.toAdd) (B.polarizedSchroedingerLp ψ V μ p hψ hm
      ⟨1, ofAdd (0, h.right.toAdd.2)⟩
      (B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (h.right.toAdd.1, 0)⟩ f)),
    coeFn_polarizedSchroedingerLp_modulation hψ hm h.right.toAdd.2
      (B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (h.right.toAdd.1, 0)⟩ f),
    coeFn_polarizedSchroedingerLp hψ hm ⟨1, ofAdd (h.right.toAdd.1, 0)⟩ f] with u h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4]
  simp [AddChar.map_add_eq_mul, smul_smul]

end Polarized

section HalfForm

variable [Invertible (2 : R)]

/-- For a unitary `ψ` with almost everywhere strongly measurable modulations, the Schrödinger
operators preserve `Lᵖ`. -/
theorem memLp_schroedinger_apply (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    {φ : X → V} (hφ : MemLp φ p μ) :
    MemLp (B.schroedinger ψ V h φ) p μ := by
  rw [schroedinger_eq_polarizedSchroedinger]
  exact memLp_polarizedSchroedinger_apply hψ hm _ hφ

variable (B ψ V μ p) in
/-- **The Schrödinger representation on `Lᵖ`.** For a unitary character `ψ` with almost
everywhere strongly measurable modulations `u ↦ ψ (B u y)` and a translation-invariant measure `μ`
on `X`, the operators `ρψ(t, (x, y)) φ (u) = ψ (t + B u y + ½ B x y) φ (u + x)` act on
`Lᵖ(X, μ; V)` (`LinearMap.coeFn_schroedingerLp`) by isometries
(`LinearMap.norm_schroedingerLp_apply`). For `p = 2` and `V = ℂ` these are the operators of the
Hilbert Schrödinger model; strong continuity is `LinearMap.continuous_schroedingerLp_apply`. -/
def schroedingerLp (hψ : ∀ c, ‖ψ c‖ = 1) (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) :
    Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension
      (Lp V p μ) :=
  (B.polarizedSchroedingerLp ψ V μ p hψ hm).comp
    (B.polarizedForm.polarizationEquiv : _ ≃* _).toMonoidHom

/-- The Schrödinger representation on `Lᵖ` is the polarized one transported along the
isomorphism `(t, w) ↦ (t + ½B'(w, w), w)` of polarized coordinates. -/
theorem schroedingerLp_eq_polarizedSchroedingerLp (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    B.schroedingerLp ψ V μ p hψ hm h =
      B.polarizedSchroedingerLp ψ V μ p hψ hm (B.polarizedForm.polarizationEquiv h) :=
  (rfl)

/-- The representative of the Schrödinger operator of `h` on `f ∈ Lᵖ` is almost everywhere
`u ↦ ψ (t + B u y + ½ B x y) f (u + x)`. -/
theorem coeFn_schroedingerLp (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : Lp V p μ) :
    B.schroedingerLp ψ V μ p hψ hm h f =ᵐ[μ] B.schroedinger ψ V h f := by
  rw [schroedingerLp_eq_polarizedSchroedingerLp, schroedinger_eq_polarizedSchroedinger]
  exact coeFn_polarizedSchroedingerLp hψ hm _ f

/-- On the class of an `Lᵖ` function, the Schrödinger operator on `Lᵖ` is the class of the
pointwise operator: the inclusion of `Lᵖ` functions intertwines the two actions. -/
theorem schroedingerLp_toLp (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    {φ : X → V} (hφ : MemLp φ p μ) :
    B.schroedingerLp ψ V μ p hψ hm h (hφ.toLp φ) =
      (memLp_schroedinger_apply hψ hm h hφ).toLp _ := by
  rw [schroedingerLp_eq_polarizedSchroedingerLp, polarizedSchroedingerLp_toLp hψ hm _ hφ]
  exact MemLp.toLp_congr _ _ (by rw [schroedinger_eq_polarizedSchroedinger])

/-- **The Schrödinger operators are isometries of `Lᵖ`.** -/
@[simp]
theorem norm_schroedingerLp_apply (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : Lp V p μ) :
    ‖B.schroedingerLp ψ V μ p hψ hm h f‖ = ‖f‖ := by
  rw [schroedingerLp_eq_polarizedSchroedingerLp, norm_polarizedSchroedingerLp_apply]

/-- The centre of the Heisenberg group acts on `Lᵖ` by the character `ψ`. -/
@[simp]
theorem schroedingerLp_inl (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (t : C) :
    B.schroedingerLp ψ V μ p hψ hm (FactorSet.inl _ (ofAdd t)) = ψ t • LinearMap.id := by
  rw [schroedingerLp_eq_polarizedSchroedingerLp, ← FactorSet.groupExtension_inl,
    GroupExtension.Equiv.map_inl, FactorSet.groupExtension_inl, polarizedSchroedingerLp_inl]

end HalfForm

end LinearMap
