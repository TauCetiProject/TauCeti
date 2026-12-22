/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import TauCeti.RepresentationTheory.WeilDeligne.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Range
import TauCeti.LinearAlgebra.JordanChevalley.Commuting
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.RepresentationTheory.WeilDeligne.FiniteInertia
import TauCeti.RepresentationTheory.WeilDeligne.FrobeniusUnipotent

/-!
# Frobenius semisimplification of a Weil–Deligne parameter

Let `(V, r, N)` be a finite-dimensional raw Weil–Deligne parameter with finite inertia image over a
field of characteristic zero. Its **Frobenius semisimplification** is the parameter `(V, r^ss, N)`
with the same monodromy, where `r^ss(w)` is the semisimple factor of the multiplicative
Jordan–Chevalley decomposition of `r(w)`, for *every* `w`.

This definition makes no choice of a Frobenius lift. That `r^ss` is multiplicative is the point of
the construction. Let `Φ` be an element whose degree generates the degree image, such as an
arithmetic Frobenius, and let `r(Φ) = s u` be its multiplicative Jordan decomposition. The unipotent
factor of `r(Φ ^ m σ)`, for `σ` in the inertia, is `u ^ m`
(`TauCeti.WeilDeligneParameter.unipotentPart_r_of_deg_eq_zpow`), and `u` centralizes the image of
`r`. So `r^ss(Φ ^ m σ) = r(Φ ^ m σ) u ^ (-m)`, Deligne's formula
(`TauCeti.WeilDeligneParameter.frobeniusSemisimplification_r_of_deg_eq_zpow`), and the right-hand
side does not depend on the lift `Φ`.

Characteristic zero is needed. In characteristic `p` the inertia may act through a nontrivial
unipotent of order `p`, and then the semisimple factors of the `r(w)` need not be multiplicative.

## Main definitions

* `TauCeti.WeilDeligneParameter.frobeniusSemisimplification`: the parameter `(V, r^ss, N)`.
* `TauCeti.WeilDeligneParameter.Hom.frobeniusSemisimplification`,
  `TauCeti.WeilDeligneParameter.Iso.frobeniusSemisimplification`: functoriality.

## Main results

* `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_r_of_deg_eq_zpow`: Deligne's formula,
  for any choice of `Φ`.
* `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_r_of_mem_ker`: the action of inertia is
  unchanged, and `TauCeti.WeilDeligneParameter.charpoly_frobeniusSemisimplification_r`: so are the
  characteristic polynomials.
* `TauCeti.WeilDeligneParameter.isFrobeniusSemisimple_frobeniusSemisimplification`: the result is
  Frobenius semisimple. `TauCeti.WeilDeligneParameter.exists_frobeniusSemisimple` collects these
  properties in one existence statement.
* `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_eq_self_iff`: the
  construction fixes exactly the Frobenius-semisimple parameters, so it is idempotent
  (`TauCeti.WeilDeligneParameter.frobeniusSemisimplification_idem`).

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §§8.5–8.6, p. 570.
-/

public section

noncomputable section

namespace TauCeti.WeilDeligneParameter

open LinearMap.GeneralLinearGroup

variable {E W V V' V'' : Type*} [Field E] [CharZero E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup V'] [Module E V'] [FiniteDimensional E V']
  [AddCommGroup V''] [Module E V''] [FiniteDimensional E V'']
  {deg : W →* Multiplicative ℤ} {q : ℕ}

section UnipotentFactor

variable (D : WeilDeligneParameter E W V deg q) (hI : (D.r '' (deg.ker : Set W)).Finite)

include hI

/-- **The unipotent factors of the Weil action.** Let the inertia image be finite, and let the
degree of `Φ` generate the degree image. If `w` has the degree of `Φ ^ m`, then the unipotent factor
of `r(w)` is the `m`-th power of the unipotent factor of `r(Φ)`. -/
theorem unipotentPart_r_of_deg_eq_zpow {Φ : W} (hΦ : deg.range = Subgroup.zpowers (deg Φ)) {w : W}
    {m : ℤ} (hw : deg w = deg Φ ^ m) :
    unipotentPart (D.r.toHomUnits w) = unipotentPart (D.r.toHomUnits Φ) ^ m := by
  set u := unipotentPart (D.r.toHomUnits Φ)
  set s := semisimplePart (D.r.toHomUnits Φ)
  have hsu : Commute s u := commute_semisimplePart_unipotentPart _
  have huw : Commute (u ^ m) (D.r.toHomUnits w) :=
    (D.commute_unipotentPart_r_of_range_eq_zpowers hI hΦ w).zpow_left m
  -- `r(w)` and `r(Φ) ^ m = s ^ m * u ^ m` have a common power, so a power of `r(w) * u ^ (-m)` is a
  -- power of `s`.
  obtain ⟨n, hn, hpow⟩ := D.exists_pow_r_eq_pow_r_of_deg_eq hI (w' := Φ ^ m) (hw.trans (by simp))
  have hpow' : D.r.toHomUnits w ^ n = (s ^ m * u ^ m) ^ n := by
    rw [← hsu.mul_zpow, semisimplePart_mul_unipotentPart, ← map_zpow]
    exact Units.ext (by simpa only [Units.val_pow_eq_pow_val, MonoidHom.coe_toHomUnits] using hpow)
  have hss : IsSemisimple (D.r.toHomUnits w * (u ^ m)⁻¹) := by
    rw [← isSemisimple_pow_iff (Nat.cast_ne_zero.2 hn), huw.symm.inv_right.mul_pow, hpow',
      (hsu.zpow_zpow m m).mul_pow, inv_pow, mul_inv_cancel_right]
    exact ((isSemisimple_semisimplePart _).zpow m).pow n
  rw [unipotentPart_def]
  exact (congrArg Prod.snd ((eq_jordanDecomposition_iff (D.r.toHomUnits w) _ (u ^ m)).2
    ⟨hss, (isUnipotent_unipotentPart _).zpow m, huw.symm.mul_left (.inv_left (.refl _)),
      (inv_mul_cancel_right _ _).symm⟩)).symm

/-- An element of degree zero acts semisimply. -/
theorem unipotentPart_r_eq_one_of_mem_ker {w : W} (hw : w ∈ deg.ker) :
    unipotentPart (D.r.toHomUnits w) = 1 := by
  obtain ⟨Φ, hΦ⟩ := deg.exists_range_eq_zpowers
  rw [D.unipotentPart_r_of_deg_eq_zpow hI hΦ (m := 0) (by simpa using hw), zpow_zero]

/-- The unipotent factors of the Weil action are multiplicative. -/
theorem unipotentPart_r_mul (w w' : W) :
    unipotentPart (D.r.toHomUnits (w * w')) =
      unipotentPart (D.r.toHomUnits w) * unipotentPart (D.r.toHomUnits w') := by
  obtain ⟨Φ, hΦ⟩ := deg.exists_range_eq_zpowers
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hΦ ▸ ⟨w, rfl⟩ : deg w ∈ Subgroup.zpowers (deg Φ))
  obtain ⟨m', hm'⟩ :=
    Subgroup.mem_zpowers_iff.1 (hΦ ▸ ⟨w', rfl⟩ : deg w' ∈ Subgroup.zpowers (deg Φ))
  rw [D.unipotentPart_r_of_deg_eq_zpow hI hΦ hm.symm,
    D.unipotentPart_r_of_deg_eq_zpow hI hΦ hm'.symm,
    D.unipotentPart_r_of_deg_eq_zpow hI hΦ (m := m + m') (by rw [map_mul, zpow_add, hm, hm']),
    zpow_add]

/-- The unipotent factor of the action of one element centralizes the Weil action. -/
theorem commute_unipotentPart_r (w w' : W) :
    Commute (unipotentPart (D.r.toHomUnits w)) (D.r.toHomUnits w') := by
  obtain ⟨Φ, hΦ⟩ := deg.exists_range_eq_zpowers
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hΦ ▸ ⟨w, rfl⟩ : deg w ∈ Subgroup.zpowers (deg Φ))
  rw [D.unipotentPart_r_of_deg_eq_zpow hI hΦ hm.symm]
  exact (D.commute_unipotentPart_r_of_range_eq_zpowers hI hΦ w').zpow_left m

omit [CharZero E] hI in
/-- The semisimple factor of the action of a Weil element scales the monodromy as the action
does. -/
private theorem semisimplePart_r_conj_N [PerfectField E] (w : W) :
    (semisimplePart (D.r.toHomUnits w) : Module.End E V) * D.N *
        ((semisimplePart (D.r.toHomUnits w))⁻¹ : LinearMap.GeneralLinearGroup E V) =
      (q : E) ^ (deg w).toAdd • D.N := by
  set g := D.r.toHomUnits w with hg
  have hs : semisimplePart g = g * (unipotentPart g)⁻¹ :=
    eq_mul_inv_of_mul_eq (semisimplePart_mul_unipotentPart _)
  have hN : ((unipotentPart g)⁻¹ : LinearMap.GeneralLinearGroup E V) * D.N *
      (unipotentPart g : Module.End E V) = D.N := by
    rw [mul_assoc, ← (D.commute_unipotentPart_N w).eq, Units.inv_mul_cancel_left]
  have hr : (g : Module.End E V) * D.N * (g⁻¹ : LinearMap.GeneralLinearGroup E V) =
      (q : E) ^ (deg w).toAdd • D.N := by
    rw [← D.conj_N w, hg, ← map_inv, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]
  rw [hs, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, ← hr]
  conv_rhs => rw [← hN]
  simp only [mul_assoc]

/-- The semisimple factors of the Weil action are multiplicative. -/
theorem semisimplePart_r_mul (w w' : W) :
    semisimplePart (D.r.toHomUnits (w * w')) =
      semisimplePart (D.r.toHomUnits w) * semisimplePart (D.r.toHomUnits w') := by
  have h (x : W) : semisimplePart (D.r.toHomUnits x) =
      D.r.toHomUnits x * (unipotentPart (D.r.toHomUnits x))⁻¹ :=
    eq_mul_inv_of_mul_eq (semisimplePart_mul_unipotentPart _)
  -- The unipotent factor of `r(w)` commutes with `r(w')` and with its unipotent factor.
  have hc := (D.commute_unipotentPart_r hI w w').inv_left.eq
  have hu := (commute_unipotentPart_left_of_commute
    (D.commute_unipotentPart_r hI w w').symm).inv_inv.eq
  rw [h, h, h, D.unipotentPart_r_mul hI, map_mul]
  set g := D.r.toHomUnits w
  set g' := D.r.toHomUnits w'
  calc g * g' * (unipotentPart g * unipotentPart g')⁻¹
      = g * g' * ((unipotentPart g')⁻¹ * (unipotentPart g)⁻¹) := by rw [mul_inv_rev]
    _ = g * (g' * (unipotentPart g)⁻¹) * (unipotentPart g')⁻¹ := by
        rw [hu]
        simp only [mul_assoc]
    _ = g * (unipotentPart g)⁻¹ * (g' * (unipotentPart g')⁻¹) := by
        rw [← hc]
        simp only [mul_assoc]

/-- The semisimple factors of the Weil action, as a homomorphism to the general linear group. -/
private def semisimplePartHom : W →* LinearMap.GeneralLinearGroup E V where
  toFun w := semisimplePart (D.r.toHomUnits w)
  map_one' := by rw [map_one, semisimplePart_eq_self isSemisimple_one]
  map_mul' := D.semisimplePart_r_mul hI

private theorem semisimplePartHom_apply (w : W) :
    D.semisimplePartHom hI w = semisimplePart (D.r.toHomUnits w) :=
  rfl

end UnipotentFactor

section Definition

variable [SeparatelyContinuousMul W] (D : WeilDeligneParameter E W V deg q)
  (hI : (D.r '' (deg.ker : Set W)).Finite)

/-- **The Frobenius semisimplification** `(V, r^ss, N)` of a parameter `(V, r, N)` with finite
inertia image over a field of characteristic zero: `r^ss(w)` is the semisimple factor of the
multiplicative Jordan–Chevalley decomposition of `r(w)`, and the monodromy is unchanged. No
Frobenius lift is chosen; for each lift `Φ` the action is given by Deligne's formula
`r^ss(Φ ^ m σ) = r(Φ ^ m σ) u ^ (-m)`, with `u` the unipotent factor of `r(Φ)`
(`frobeniusSemisimplification_r_of_deg_eq_zpow`). -/
def frobeniusSemisimplification : WeilDeligneParameter E W V deg q where
  r := (Units.coeHom (Module.End E V)).comp (D.semisimplePartHom hI)
  isOpen_ker := by
    refine Subgroup.isOpen_mono (fun w hw ↦ ?_) D.isOpen_ker
    have hw' : D.r.toHomUnits w = 1 := Units.ext (MonoidHom.mem_ker.1 hw)
    simp [MonoidHom.mem_ker, semisimplePartHom_apply, hw']
  N := D.N
  isNilpotent_N := D.isNilpotent_N
  conj_N w := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv (D.semisimplePartHom hI),
      Units.coeHom_apply, Units.coeHom_apply, semisimplePartHom_apply]
    exact D.semisimplePart_r_conj_N w

/-- The Weil action of the Frobenius semisimplification is given by the semisimple factors of the
multiplicative Jordan–Chevalley decomposition. -/
@[simp]
theorem toHomUnits_frobeniusSemisimplification_r (w : W) :
    (D.frobeniusSemisimplification hI).r.toHomUnits w = semisimplePart (D.r.toHomUnits w) :=
  Units.ext rfl

/-- The Weil action of the Frobenius semisimplification is given by the semisimple factors of the
multiplicative Jordan–Chevalley decomposition. -/
@[simp]
theorem frobeniusSemisimplification_r (w : W) :
    (D.frobeniusSemisimplification hI).r w =
      (semisimplePart (D.r.toHomUnits w) : Module.End E V) :=
  (rfl)

/-- Frobenius semisimplification does not change the monodromy. -/
@[simp]
theorem frobeniusSemisimplification_N : (D.frobeniusSemisimplification hI).N = D.N :=
  (rfl)

/-- **Deligne's formula.** Let the degree of `Φ` generate the degree image, and let `u` be the
unipotent factor of `r(Φ)`. An element `w` of the degree of `Φ ^ m` acts on the Frobenius
semisimplification by `r(w) u ^ (-m)`. Since the left side does not mention `Φ`, the right side is
independent of its choice. -/
theorem frobeniusSemisimplification_r_of_deg_eq_zpow {Φ : W}
    (hΦ : deg.range = Subgroup.zpowers (deg Φ)) {w : W} {m : ℤ} (hw : deg w = deg Φ ^ m) :
    (D.frobeniusSemisimplification hI).r w =
      D.r w * ((unipotentPart (D.r.toHomUnits Φ) ^ (-m) : LinearMap.GeneralLinearGroup E V) :
        Module.End E V) := by
  rw [frobeniusSemisimplification_r, zpow_neg, ← D.unipotentPart_r_of_deg_eq_zpow hI hΦ hw,
    ← D.r.coe_toHomUnits w, ← Units.val_mul]
  exact congrArg _ (eq_mul_inv_of_mul_eq (semisimplePart_mul_unipotentPart _))

/-- Frobenius semisimplification does not change the action of the inertia. -/
theorem frobeniusSemisimplification_r_of_mem_ker {w : W} (hw : w ∈ deg.ker) :
    (D.frobeniusSemisimplification hI).r w = D.r w := by
  have h := semisimplePart_mul_unipotentPart (D.r.toHomUnits w)
  rw [D.unipotentPart_r_eq_one_of_mem_ker hI hw, mul_one] at h
  rw [frobeniusSemisimplification_r, h, MonoidHom.coe_toHomUnits]

/-- The Frobenius semisimplification has the same inertia image, so it has finite inertia image. -/
theorem image_frobeniusSemisimplification_r_ker :
    (D.frobeniusSemisimplification hI).r '' (deg.ker : Set W) = D.r '' (deg.ker : Set W) :=
  Set.image_congr fun _ hw ↦ D.frobeniusSemisimplification_r_of_mem_ker hI hw

/-- **Frobenius semisimplification does not change characteristic polynomials.** -/
theorem charpoly_frobeniusSemisimplification_r (w : W) :
    ((D.frobeniusSemisimplification hI).r w).charpoly = (D.r w).charpoly := by
  rw [frobeniusSemisimplification_r, charpoly_semisimplePart, MonoidHom.coe_toHomUnits]

/-- Every element acts semisimply on the Frobenius semisimplification. -/
theorem isSemisimple_frobeniusSemisimplification_r (w : W) :
    Module.End.IsSemisimple ((D.frobeniusSemisimplification hI).r w) :=
  (isSemisimple_def _).1 (isSemisimple_semisimplePart _)

/-- **The Frobenius semisimplification is Frobenius semisimple.** -/
@[simp]
theorem isFrobeniusSemisimple_frobeniusSemisimplification :
    (D.frobeniusSemisimplification hI).IsFrobeniusSemisimple :=
  (isFrobeniusSemisimple_def _).2 fun w _ ↦ D.isSemisimple_frobeniusSemisimplification_r hI w

include hI in
/-- **Existence of the Frobenius semisimplification.** A parameter with finite inertia image over a
field of characteristic zero has a Frobenius-semisimple companion with the same monodromy, the same
action of the inertia and the same characteristic polynomials: `D.frobeniusSemisimplification hI`
is one. -/
theorem exists_frobeniusSemisimple :
    ∃ Dss : WeilDeligneParameter E W V deg q, Dss.IsFrobeniusSemisimple ∧ Dss.N = D.N ∧
      (∀ w ∈ deg.ker, Dss.r w = D.r w) ∧ ∀ w, (Dss.r w).charpoly = (D.r w).charpoly :=
  ⟨D.frobeniusSemisimplification hI, D.isFrobeniusSemisimple_frobeniusSemisimplification hI,
    D.frobeniusSemisimplification_N hI, fun _ hw ↦ D.frobeniusSemisimplification_r_of_mem_ker hI hw,
    D.charpoly_frobeniusSemisimplification_r hI⟩

/-- **Frobenius semisimplification fixes exactly the Frobenius-semisimple parameters.** -/
@[simp]
theorem frobeniusSemisimplification_eq_self_iff :
    D.frobeniusSemisimplification hI = D ↔ D.IsFrobeniusSemisimple := by
  refine ⟨fun h ↦ h ▸ D.isFrobeniusSemisimple_frobeniusSemisimplification hI, fun h ↦ ?_⟩
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) rfl
  by_cases hw : w ∈ deg.ker
  · exact D.frobeniusSemisimplification_r_of_mem_ker hI hw
  · rw [frobeniusSemisimplification_r, semisimplePart_eq_self, MonoidHom.coe_toHomUnits]
    rw [isSemisimple_def, MonoidHom.coe_toHomUnits]
    exact h.isSemisimple fun h0 ↦ hw (MonoidHom.mem_ker.2 (toAdd_eq_zero.1 h0))

/-- **Frobenius semisimplification is idempotent.** -/
theorem frobeniusSemisimplification_idem :
    (D.frobeniusSemisimplification hI).frobeniusSemisimplification
        (by rwa [image_frobeniusSemisimplification_r_ker]) =
      D.frobeniusSemisimplification hI :=
  (frobeniusSemisimplification_eq_self_iff _ _).2
    (D.isFrobeniusSemisimple_frobeniusSemisimplification hI)

end Definition

section Functoriality

variable [SeparatelyContinuousMul W] {D : WeilDeligneParameter E W V deg q}
  {D' : WeilDeligneParameter E W V' deg q} {D'' : WeilDeligneParameter E W V'' deg q}
  (hI : (D.r '' (deg.ker : Set W)).Finite) (hI' : (D'.r '' (deg.ker : Set W)).Finite)
  (hI'' : (D''.r '' (deg.ker : Set W)).Finite)

/-- **Frobenius semisimplification is functorial**: a morphism of parameters is also a morphism
between the Frobenius semisimplifications. -/
def Hom.frobeniusSemisimplification (f : Hom D D') :
    Hom (D.frobeniusSemisimplification hI) (D'.frobeniusSemisimplification hI') where
  toLinearMap := f.toLinearMap
  isIntertwining' w := by
    rw [frobeniusSemisimplification_r, frobeniusSemisimplification_r]
    exact comp_semisimplePart_eq_of_comp_eq _ _ _
      (by simpa only [MonoidHom.coe_toHomUnits] using f.comp_r w)
  comp_N := f.comp_N

@[simp]
theorem Hom.frobeniusSemisimplification_apply (f : Hom D D') (v : V) :
    f.frobeniusSemisimplification hI hI' v = f v :=
  (rfl)

@[simp]
theorem Hom.frobeniusSemisimplification_id :
    (Hom.id D).frobeniusSemisimplification hI hI = Hom.id (D.frobeniusSemisimplification hI) :=
  Hom.ext (LinearMap.ext fun v ↦ by simp)

@[simp]
theorem Hom.frobeniusSemisimplification_comp (g : Hom D' D'') (f : Hom D D') :
    (g.comp f).frobeniusSemisimplification hI hI'' =
      (g.frobeniusSemisimplification hI' hI'').comp (f.frobeniusSemisimplification hI hI') :=
  Hom.ext (LinearMap.ext fun v ↦ by simp)

/-- An isomorphism of parameters is also an isomorphism between the Frobenius
semisimplifications. -/
def Iso.frobeniusSemisimplification (f : Iso D D') :
    Iso (D.frobeniusSemisimplification hI) (D'.frobeniusSemisimplification hI') :=
  Iso.ofBijective (f.toHom.frobeniusSemisimplification hI hI') (by
    rw [show ⇑(f.toHom.frobeniusSemisimplification hI hI') = f from funext fun v ↦ by simp]
    exact f.bijective)

@[simp]
theorem Iso.toHom_frobeniusSemisimplification (f : Iso D D') :
    (f.frobeniusSemisimplification hI hI').toHom = f.toHom.frobeniusSemisimplification hI hI' :=
  Iso.toHom_ofBijective _ _

@[simp]
theorem Iso.frobeniusSemisimplification_apply (f : Iso D D') (v : V) :
    f.frobeniusSemisimplification hI hI' v = f v := by
  simp [Iso.frobeniusSemisimplification]

@[simp]
theorem Iso.toLinearEquiv_frobeniusSemisimplification (f : Iso D D') :
    (f.frobeniusSemisimplification hI hI').toLinearEquiv = f.toLinearEquiv :=
  LinearEquiv.ext fun v ↦ by
    rw [Iso.coe_toLinearEquiv, Iso.frobeniusSemisimplification_apply, Iso.coe_toLinearEquiv]

/-- **Frobenius semisimplification commutes with transport** along a linear equivalence. -/
theorem frobeniusSemisimplification_transport (e : V ≃ₗ[E] V')
    (h : ((D.transport e).r '' (deg.ker : Set W)).Finite) :
    (D.transport e).frobeniusSemisimplification h =
      (D.frobeniusSemisimplification hI).transport e := by
  rw [((D.transportIso e).frobeniusSemisimplification hI h).eq_transport,
    Iso.toLinearEquiv_frobeniusSemisimplification, transportIso_toLinearEquiv]

end Functoriality

end TauCeti.WeilDeligneParameter
