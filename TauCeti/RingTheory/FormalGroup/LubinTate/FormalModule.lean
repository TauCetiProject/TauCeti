/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.FormalGroup.LubinTate.Interpolation
public import TauCeti.RingTheory.FormalGroup.LubinTate.Polynomial
public import TauCeti.RingTheory.FormalGroup.Module.Basic
public import TauCeti.RingTheory.FormalGroup.Module.Height.Basic
import TauCeti.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The Lubin–Tate formal module

A Lubin–Tate series `f` for a uniformizer `π` over a discrete valuation ring `O` with finite
residue field determines a commutative formal group law `F_f` and an action of `O` on that law.
The action of `π` is exactly `f`, so the iterates of the given series are the multiplication
maps defining the successive torsion modules.

For two Lubin–Tate series `f` and `g` for the same `π` and every `a ∈ O`, the unique series
`[a]_(f, g)` with zero constant term, linear coefficient `a` and `f ∘ [a]_(f, g) = [a]_(f, g) ∘ g`
is a homomorphism of formal modules `F_g → F_f`, and every homomorphism of formal modules
`F_g → F_f` is of this form. These homomorphisms compose as `[a]_(f, g) ∘ [b]_(g, h) = [a b]_(f, h)`
and add as `F_f([a]_(f, g), [b]_(f, g)) = [a + b]_(f, g)`, and `[a]_(f, f)` is the action `[a]_f`.
For a unit `u` of `O`, `[u]_(f, g)` is an isomorphism with inverse `[u⁻¹]_(g, f)`, transporting the
formal module structure of `F_g` to that of `F_f`. For `u = 1` it is the unique strict isomorphism
of formal modules `F_g → F_f`, that is, the unique strict isomorphism of formal group laws carrying
the formal module structure of `F_g` to that of `F_f`; equivalently, intertwining `g` with `f`.
So up to a unique strict isomorphism the Lubin–Tate formal module depends only on `π`, not on the
chosen series. These comparisons are compatible with base change along `φ : O → O'` whenever
`φ π` is a uniformizer of the discrete valuation ring `O'` and the image of `f` is Lubin–Tate
for it.

We use the solutions `TauCeti.IsLubinTateInterpolant` of Lubin–Tate interpolation
(`TauCeti.exists_lubinTate_interpolation`). Composition of solutions corresponds on linear terms
to matrix multiplication. In particular the two ternary series in the associative law both
interpolate the sum of the three variables.

## Main definitions

* `TauCeti.IsLubinTateSeries.formalGroup`: the Lubin–Tate formal group law `F_f`.
* `TauCeti.IsLubinTateSeries.formalModule`: its formal `O`-module structure.
* `TauCeti.IsLubinTateSeries.formalModuleHom`: the homomorphism `[a]_(f, g) : F_g → F_f`.
* `TauCeti.IsLubinTateSeries.formalGroupIso`: the isomorphism `[u]_(f, g) : F_g → F_f` of a unit.

## Main results

* `TauCeti.exists_formalModule_of_isLubinTateSeries`: the Lubin–Tate theorem.
* `TauCeti.IsLubinTateSeries.isLubinTateInterpolant_formalGroup`,
  `TauCeti.IsLubinTateSeries.isLubinTateInterpolant_formalModuleHom` and
  `TauCeti.IsLubinTateSeries.isLubinTateInterpolant_formalModule_act`: the group law, the
  homomorphisms `[a]_(f, g)` and the scalar series `[a]_f` as solutions of interpolation problems.
* `TauCeti.IsLubinTateSeries.formalModule_height_eq_one`: the `FormalModule.height` of
  the Lubin–Tate module, computed on its special fibre, is one.
* `TauCeti.IsLubinTateSeries.map_formalModule_act_uniformizer` and
  `TauCeti.IsLubinTateSeries.map_formalModule_act_uniformizer_pow`: over every ring in which `π`
  becomes zero, multiplication by `π` is `X ↦ X ^ q` and multiplication by `π ^ m` is
  `X ↦ X ^ (q ^ m)`.
* `TauCeti.IsLubinTateSeries.formalModule_act_natCast_of_X_add_one_pow_sub_one`: on the formal
  module of `(X + 1) ^ k - 1`, multiplication by `n` is `(X + 1) ^ n - 1`.
* `TauCeti.IsLubinTateSeries.eq_formalModuleHom`: every homomorphism of formal modules
  `F_g → F_f` is `[a]_(f, g)` for its linear coefficient `a`.
* `TauCeti.IsLubinTateSeries.formalModuleHom_comp_formalModuleHom` and
  `TauCeti.IsLubinTateSeries.formalModuleHom_add`: composition and addition of the `[a]_(f, g)`.
* `TauCeti.IsLubinTateSeries.eq_formalGroupIso_one`: `[1]_(f, g)` is the unique strict
  isomorphism of formal modules `F_g → F_f`.
* `TauCeti.IsLubinTateSeries.eq_formalGroupIso_iff`: `[u]_(f, g)` is the unique isomorphism
  `F_g → F_f` with linear coefficient `u` intertwining `g` with `f`.
* `TauCeti.IsLubinTateSeries.formalModule_conj_formalGroupIso`: `[u]_(f, g)` is an isomorphism of
  formal modules.
* `TauCeti.IsLubinTateSeries.map_formalModuleHom_toPowerSeries`: the construction commutes with
  base change along `φ : O → O'`, when `φ π` is a uniformizer of `O'` and the image of `f` is
  Lubin–Tate for it. The lemma `TauCeti.IsLubinTateSeries.map_of_irreducible` supplies the
  Lubin–Tate condition for the other image series.
* `TauCeti.IsLubinTateSeries.map_formalGroupIso`: the coordinate isomorphism `[u]_(f, g)`
  commutes with the same base change, including the strict comparison for `u = 1`.
* `TauCeti.IsLubinTatePolynomial.formalModule_act_uniformizer_pow`: for a Lubin–Tate polynomial
  `f`, multiplication by `π ^ k` is the `k`-th iterate of `f`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §1, Theorem 1 and the paragraph following it.
-/

public section

noncomputable section

namespace TauCeti.IsLubinTateSeries

open MvPowerSeries IsLocalRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {π : O} {f g h : PowerSeries O}
variable (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)
  (hh : IsLubinTateSeries π (Nat.card (ResidueField O)) h) (hπ : Irreducible π)

include hf hπ

/-- The formal group law determined by a Lubin–Tate series for a uniformizer. -/
def formalGroup : FormalGroup O where
  toPowerSeries := hf.interpolant hf hπ (fun _ ↦ 1)
  zero_constantCoeff := (hf.isLubinTateInterpolant_interpolant hf hπ _).constantCoeff_eq_zero
  lin_coeff_X := (hf.isLubinTateInterpolant_interpolant hf hπ _).coeff_single 0
  lin_coeff_Y := (hf.isLubinTateInterpolant_interpolant hf hπ _).coeff_single 1
  assoc := by
    have h₀ := hf.constantCoeff_eq_zero
    have h := hf.isLubinTateInterpolant_interpolant hf hπ (fun _ : Fin 2 ↦ 1)
    have x := isLubinTateInterpolant_X h₀ (σ := Fin 3)
    apply IsLubinTateInterpolant.unique hf hf hπ
      (h.subst_pair h₀ h₀ (h.subst_pair h₀ h₀ (x 0) (x 1)) (x 2))
    simpa only [add_assoc] using h.subst_pair h₀ h₀ (x 0) (h.subst_pair h₀ h₀ (x 1) (x 2))

/-- The Lubin–Tate formal group law `F_f` solves the interpolation problem for `f` and `f` with
linear form `X + Y`. -/
theorem isLubinTateInterpolant_formalGroup :
    IsLubinTateInterpolant f f (fun _ ↦ 1) (hf.formalGroup hπ).toPowerSeries :=
  hf.isLubinTateInterpolant_interpolant hf hπ _

instance : (hf.formalGroup hπ).IsComm where
  comm := by
    have h₀ := hf.constantCoeff_eq_zero
    have h := hf.isLubinTateInterpolant_formalGroup hπ
    have x := isLubinTateInterpolant_X h₀ (σ := Fin 2)
    apply IsLubinTateInterpolant.unique hf hf hπ h
    convert h.subst_pair h₀ h₀ (x 1) (x 0) using 1
    funext i
    fin_cases i <;> simp

/-- The interpolation solution with linear coefficient `a`, as a homomorphism `F_g → F_f`. -/
private def hom (a : O) : FormalGroupHom (hg.formalGroup hπ) (hf.formalGroup hπ) where
  toPowerSeries := hf.interpolant hg hπ (fun _ : Unit ↦ a)
  zero_constantCoeff := (hf.isLubinTateInterpolant_interpolant hg hπ _).constantCoeff_eq_zero
  hom := by
    have hf₀ := hf.constantCoeff_eq_zero
    have hg₀ := hg.constantCoeff_eq_zero
    have u := hf.isLubinTateInterpolant_interpolant hg hπ (fun _ : Unit ↦ a)
    have x := isLubinTateInterpolant_X hg₀ (σ := Fin 2)
    apply IsLubinTateInterpolant.unique hf hg hπ
      (u.powerSeries_subst hg₀ hg₀ (hg.isLubinTateInterpolant_formalGroup hπ))
    simp only [PowerSeries.toMvPowerSeries_eq_subst]
    have hp := (hf.isLubinTateInterpolant_formalGroup hπ).subst_pair hf₀ hg₀
      (u.powerSeries_subst hg₀ hg₀ (x 0)) (u.powerSeries_subst hg₀ hg₀ (x 1))
    convert hp using 1
    · funext i
      fin_cases i <;> simp
    · congr 1
      funext i
      fin_cases i <;> rfl

private theorem solution_hom (a : O) :
    IsLubinTateInterpolant f g (fun _ : Unit ↦ a) (hom hf hg hπ a).toPowerSeries :=
  hf.isLubinTateInterpolant_interpolant hg hπ _

include hg hh in
private theorem hom_comp (a b : O) :
    (hom hf hg hπ a).comp (hom hg hh hπ b) = hom hf hh hπ (a * b) := by
  apply FormalGroupHom.ext
  rw [FormalGroupHom.comp_toPowerSeries]
  exact ((solution_hom hf hg hπ a).powerSeries_subst hg.constantCoeff_eq_zero
    hh.constantCoeff_eq_zero (solution_hom hg hh hπ b)).unique hf hh hπ (solution_hom hf hh hπ _)

private theorem hom_add (a b : O) :
    (hom hf hg hπ (a + b)).toPowerSeries =
      subst ![(hom hf hg hπ a).toPowerSeries, (hom hf hg hπ b).toPowerSeries]
        (hf.formalGroup hπ).toPowerSeries :=
  (solution_hom hf hg hπ (a + b)).unique hf hg hπ
    ((hf.isLubinTateInterpolant_formalGroup hπ).subst_pair hf.constantCoeff_eq_zero
      hg.constantCoeff_eq_zero (solution_hom hf hg hπ a) (solution_hom hf hg hπ b))

/-- The formal module on the Lubin–Tate law. Its scalar endomorphisms interpolate `aX`. -/
def formalModule : FormalModule O (hf.formalGroup hπ) where
  isComm := inferInstance
  act := hom hf hf hπ
  coeff_one_act a := (solution_hom hf hf hπ a).coeff_single ()
  act_one := by
    apply FormalGroupHom.ext
    rw [FormalGroupHom.id_toPowerSeries]
    apply (solution_hom hf hf hπ 1).unique hf hf hπ
    simpa [PowerSeries.X_apply] using isLubinTateInterpolant_X hf.constantCoeff_eq_zero ()
  act_mul a b := (hom_comp hf hf hf hπ a b).symm
  act_add := hom_add hf hf hπ

/-! ### Homomorphisms between Lubin–Tate modules -/

/-- The homomorphism of formal modules `[a]_(f, g) : F_g → F_f` between the Lubin–Tate modules of
two Lubin–Tate series for the same uniformizer: the unique series with zero constant term and
linear coefficient `a` satisfying `f ∘ [a]_(f, g) = [a]_(f, g) ∘ g`. -/
def formalModuleHom (a : O) : FormalModule.Hom (hg.formalModule hπ) (hf.formalModule hπ) where
  toFormalGroupHom := hom hf hg hπ a
  comp_act b := ((hom_comp hf hg hg hπ a b).trans (congrArg (hom hf hg hπ) (mul_comm a b))).trans
    (hom_comp hf hf hg hπ b a).symm

/-- `[a]_(f, f)` is the action `[a]_f` of the Lubin–Tate module of `f`. -/
@[simp]
theorem formalModuleHom_self_toFormalGroupHom (a : O) :
    (hf.formalModuleHom hf hπ a).toFormalGroupHom = (hf.formalModule hπ).act a := (rfl)

/-- `[1]_(f, f)` is the identity of the Lubin–Tate module of `f`. -/
@[simp]
theorem formalModuleHom_self_one :
    hf.formalModuleHom hf hπ 1 = FormalModule.Hom.id (hf.formalModule hπ) := by
  ext : 1
  simp

/-- The series `[a]_(f, g)` solves the interpolation problem for `f` and `g` with linear form
`a X`. -/
theorem isLubinTateInterpolant_formalModuleHom (a : O) :
    IsLubinTateInterpolant f g (fun _ : Unit ↦ a) (hf.formalModuleHom hg hπ a).toPowerSeries :=
  solution_hom hf hg hπ a

/-- The series `[a]_(f, g)` is characterized by its tangent coefficient and the functional
equation `f ∘ [a]_(f, g) = [a]_(f, g) ∘ g` among series fixing the origin. -/
theorem formalModuleHom_eq_iff (a : O) (u : PowerSeries O) :
    (hf.formalModuleHom hg hπ a).toPowerSeries = u ↔
      u.constantCoeff = 0 ∧ u.coeff 1 = a ∧ f.subst u = u.subst g := by
  have hu := hf.isLubinTateInterpolant_formalModuleHom hg hπ a
  constructor
  · rintro rfl
    exact ⟨hu.constantCoeff_eq_zero, hu.coeff_single (), by
      simpa only [PowerSeries.toMvPowerSeries_unit, ← PowerSeries.subst_def] using hu.subst_eq⟩
  · rintro ⟨h₀, h₁, h⟩
    apply hu.unique hf hg hπ
    exact ⟨h₀, fun _ ↦ h₁, by
      simpa only [PowerSeries.toMvPowerSeries_unit, ← PowerSeries.subst_def] using h⟩

/-- The linear coefficient of `[a]_(f, g)` is `a`. -/
@[simp]
theorem coeff_one_formalModuleHom (a : O) :
    PowerSeries.coeff 1 (hf.formalModuleHom hg hπ a).toPowerSeries = a :=
  ((hf.formalModuleHom_eq_iff hg hπ a _).1 rfl).2.1

include hg hh in
/-- `[a]_(f, g) ∘ [b]_(g, h) = [a b]_(f, h)`. -/
@[simp]
theorem formalModuleHom_comp_formalModuleHom (a b : O) :
    (hf.formalModuleHom hg hπ a).comp (hg.formalModuleHom hh hπ b) =
      hf.formalModuleHom hh hπ (a * b) := by
  ext : 1
  rw [FormalModule.Hom.comp_toFormalGroupHom]
  exact congrArg FormalGroupHom.toPowerSeries (hom_comp hf hg hh hπ a b)

/-- `F_f([a]_(f, g), [b]_(f, g)) = [a + b]_(f, g)`. -/
theorem formalModuleHom_add (a b : O) :
    (hf.formalModuleHom hg hπ (a + b)).toPowerSeries =
      subst ![(hf.formalModuleHom hg hπ a).toPowerSeries,
        (hf.formalModuleHom hg hπ b).toPowerSeries] (hf.formalGroup hπ).toPowerSeries :=
  hom_add hf hg hπ a b

/-- `[0]_(f, g) = 0`. -/
@[simp]
theorem formalModuleHom_zero : (hf.formalModuleHom hg hπ 0).toPowerSeries = 0 :=
  (hf.formalModuleHom_eq_iff hg hπ 0 0).2 ⟨map_zero _, map_zero _, by
    rw [PowerSeries.subst_zero_of_constantCoeff_zero hf.constantCoeff_eq_zero,
      PowerSeries.subst_zero]⟩

/-! ### The scalar action -/

/-- The scalar series `[a]_f` solves the interpolation problem for `f` and `f` with linear form
`a X`. -/
theorem isLubinTateInterpolant_formalModule_act (a : O) :
    IsLubinTateInterpolant f f (fun _ : Unit ↦ a) ((hf.formalModule hπ).act a).toPowerSeries := by
  simpa only [formalModuleHom_self_toFormalGroupHom] using
    hf.isLubinTateInterpolant_formalModuleHom hf hπ a

/-- The scalar series for `a` is characterized by its tangent coefficient and commutation
with `f` among series fixing the origin. -/
theorem formalModule_act_eq_iff (a : O) (u : PowerSeries O) :
    ((hf.formalModule hπ).act a).toPowerSeries = u ↔
      u.constantCoeff = 0 ∧ u.coeff 1 = a ∧ f.subst u = u.subst f := by
  simpa only [formalModuleHom_self_toFormalGroupHom] using hf.formalModuleHom_eq_iff hf hπ a u

/-- Multiplication by the uniformizer on the Lubin–Tate formal module is the given series. -/
@[simp]
theorem formalModule_act_uniformizer : ((hf.formalModule hπ).act π).toPowerSeries = f :=
  (hf.formalModule_act_eq_iff hπ π f).2 ⟨hf.constantCoeff_eq_zero, hf.coeff_one, rfl⟩

/-- A formal group law is the Lubin–Tate law of `f` precisely when `f` is an endomorphism. -/
theorem eq_formalGroup_iff (G : FormalGroup O) :
    G = hf.formalGroup hπ ↔ ∃ u : FormalGroupHom G G, u.toPowerSeries = f := by
  refine ⟨fun e ↦ e ▸ ⟨(hf.formalModule hπ).act π, hf.formalModule_act_uniformizer hπ⟩, ?_⟩
  rintro ⟨u, rfl⟩
  apply FormalGroup.ext
  apply IsLubinTateInterpolant.unique hf hf hπ _ (hf.isLubinTateInterpolant_formalGroup hπ)
  exact ⟨G.zero_constantCoeff, Fin.forall_fin_two.mpr ⟨G.lin_coeff_X, G.lin_coeff_Y⟩, u.hom⟩

/-- On the Lubin–Tate law the action of the uniformizer determines the entire scalar action. -/
theorem eq_formalModule_iff (ρ : FormalModule O (hf.formalGroup hπ)) :
    ρ = hf.formalModule hπ ↔ (ρ.act π).toPowerSeries = f := by
  refine ⟨fun e ↦ e ▸ hf.formalModule_act_uniformizer hπ, fun h ↦ ?_⟩
  apply FormalModule.ext
  intro a
  symm
  apply (hf.formalModule_act_eq_iff hπ a _).2
  refine ⟨(ρ.act a).zero_constantCoeff, ρ.coeff_one_act a, ?_⟩
  simpa only [FormalGroupHom.comp_toPowerSeries, h] using
    congrArg FormalGroupHom.toPowerSeries (ρ.act_comp_act_comm π a)

/-- Over a ring in which the uniformizer `π` becomes zero, multiplication by `π` on the Lubin–Tate
formal module is the power map `X ↦ X ^ q`, where `q` is the residue cardinality. -/
theorem map_formalModule_act_uniformizer {S : Type*} [CommRing S] {φ : O →+* S} (hφ : φ π = 0) :
    ((hf.formalModule hπ).act π).toPowerSeries.map φ =
      PowerSeries.X ^ Nat.card (ResidueField O) := by
  rw [formalModule_act_uniformizer, hf.map_eq_X_pow]
  rwa [hπ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]

/-- Over a ring in which the uniformizer `π` becomes zero, multiplication by `π ^ m` on the
Lubin–Tate formal module is the power map `X ↦ X ^ (q ^ m)`, where `q` is the residue
cardinality. -/
theorem map_formalModule_act_uniformizer_pow {S : Type*} [CommRing S] {φ : O →+* S} (hφ : φ π = 0)
    (m : ℕ) : ((hf.formalModule hπ).act (π ^ m)).toPowerSeries.map φ =
      PowerSeries.X ^ (Nat.card (ResidueField O) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, FormalModule.act_mul, ← FormalGroupHom.map_toPowerSeries,
      FormalGroupHom.map_comp, FormalGroupHom.comp_toPowerSeries]
    simp only [FormalGroupHom.map_toPowerSeries, hf.map_formalModule_act_uniformizer hπ hφ, ih]
    have hs : PowerSeries.HasSubst ((PowerSeries.X : PowerSeries S) ^
        Nat.card (ResidueField O)) := .X_pow hf.exponent_ne_zero
    rw [PowerSeries.subst_pow hs, PowerSeries.subst_X hs, ← pow_mul, pow_succ']

/-- On the special fibre multiplication by `π ^ m` is the power map `X ↦ X ^ (q ^ m)`,
where `q` is the residue cardinality. -/
@[simp]
theorem map_residue_formalModule_act_uniformizer_pow (m : ℕ) :
    ((hf.formalModule hπ).act (π ^ m)).toPowerSeries.map (residue O) =
      PowerSeries.X ^ (Nat.card (ResidueField O) ^ m) :=
  hf.map_formalModule_act_uniformizer_pow hπ ((residue_eq_zero_iff π).2 hπ.not_isUnit) m

/-- The formal module of a Lubin–Tate series `f` for a uniformizer `π` has `O`-height one:
on the special fibre its `π`-action is `X ^ q`, where `q` is the residue cardinality. -/
theorem formalModule_height_eq_one : (hf.formalModule hπ).height = 1 := by
  have hreduce : ((hf.formalModule hπ).specialFiber.act π).toPowerSeries =
      PowerSeries.X ^ Nat.card (ResidueField O) := by
    simpa only [FormalModule.specialFiber_act, FormalGroupHom.map_toPowerSeries] using
      hf.map_formalModule_act_uniformizer hπ ((residue_eq_zero_iff π).2 hπ.not_isUnit)
  have horder : ((hf.formalModule hπ).specialFiber.act π).toPowerSeries.order =
      (Nat.card (ResidueField O) ^ 1 : ℕ) := by
    rw [hreduce, PowerSeries.order_X_pow, pow_one]
  simpa only [Nat.cast_one] using
    ((hf.formalModule hπ).height_eq_natCast_iff hπ (h := 1)).2 horder

/-! ### Coordinate independence -/

/-- Every homomorphism of formal modules `F_g → F_f` is `[a]_(f, g)` for its linear
coefficient `a`. -/
theorem eq_formalModuleHom (φ : FormalModule.Hom (hg.formalModule hπ) (hf.formalModule hπ)) :
    φ = hf.formalModuleHom hg hπ (PowerSeries.coeff 1 φ.toPowerSeries) := by
  ext : 1
  refine ((hf.formalModuleHom_eq_iff hg hπ _ _).2 ⟨φ.zero_constantCoeff, rfl, ?_⟩).symm
  have h := congrArg FormalGroupHom.toPowerSeries (φ.comp_act π)
  simp only [FormalGroupHom.comp_toPowerSeries, formalModule_act_uniformizer] at h
  exact h.symm

/-- For a unit `u`, `[u]_(f, g) ∘ [u⁻¹]_(g, f) = X`. -/
theorem formalModuleHom_subst_formalModuleHom_inv (u : Oˣ) :
    (hf.formalModuleHom hg hπ u).toPowerSeries.subst
      (hg.formalModuleHom hf hπ ↑u⁻¹).toPowerSeries = PowerSeries.X := by
  simpa only [FormalModule.Hom.comp_toFormalGroupHom, FormalGroupHom.comp_toPowerSeries,
    Units.mul_inv, formalModuleHom_self_one, FormalModule.Hom.id_toFormalGroupHom,
    FormalGroupHom.id_toPowerSeries] using congrArg (·.toPowerSeries)
      (hf.formalModuleHom_comp_formalModuleHom hg hf hπ u ↑u⁻¹)

/-- For a unit `u`, the isomorphism `[u]_(f, g) : F_g → F_f`, with inverse `[u⁻¹]_(g, f)`. For
`u = 1` this is the strict comparison of the Lubin–Tate laws of `f` and `g`. -/
def formalGroupIso (u : Oˣ) : FormalGroupIso (hg.formalGroup hπ) (hf.formalGroup hπ) :=
  .ofSubstEqX (hf.formalModuleHom hg hπ u).toFormalGroupHom
    (hg.formalModuleHom hf hπ ↑u⁻¹).toFormalGroupHom
    (hf.formalModuleHom_subst_formalModuleHom_inv hg hπ u)
    (by simpa only [inv_inv] using hg.formalModuleHom_subst_formalModuleHom_inv hf hπ u⁻¹)

@[simp]
theorem formalGroupIso_toHom (u : Oˣ) :
    (hf.formalGroupIso hg hπ u).toHom = (hf.formalModuleHom hg hπ u).toFormalGroupHom :=
  FormalGroupIso.ofSubstEqX_toHom _ _ _ _

@[simp]
theorem formalGroupIso_invHom (u : Oˣ) :
    (hf.formalGroupIso hg hπ u).invHom = (hg.formalModuleHom hf hπ ↑u⁻¹).toFormalGroupHom :=
  FormalGroupIso.ofSubstEqX_invHom _ _ _ _

/-- The isomorphism `[u]_(f, g)` is strict exactly when `u = 1`. -/
@[simp]
theorem isStrict_formalGroupIso_iff (u : Oˣ) : (hf.formalGroupIso hg hπ u).IsStrict ↔ u = 1 :=
  ⟨fun h ↦ Units.ext (by simpa using h.coeff_one), by rintro rfl; exact ⟨by simp⟩⟩

instance : (hf.formalGroupIso hg hπ 1).IsStrict :=
  (hf.isStrict_formalGroupIso_iff hg hπ 1).2 rfl

/-- An isomorphism `F_g → F_f` is `[u]_(f, g)` exactly when it has linear coefficient `u` and
intertwines `g` with `f`. -/
theorem eq_formalGroupIso_iff (e : FormalGroupIso (hg.formalGroup hπ) (hf.formalGroup hπ))
    (u : Oˣ) : e = hf.formalGroupIso hg hπ u ↔
      PowerSeries.coeff 1 e.toHom.toPowerSeries = u ∧
        f.subst e.toHom.toPowerSeries = e.toHom.toPowerSeries.subst g := by
  constructor
  · rintro rfl
    obtain ⟨-, h₁, h⟩ := (hf.formalModuleHom_eq_iff hg hπ u _).1 rfl
    rw [formalGroupIso_toHom]
    exact ⟨h₁, h⟩
  · rintro ⟨h₁, h⟩
    ext : 1
    apply FormalGroupHom.ext
    rw [formalGroupIso_toHom]
    exact ((hf.formalModuleHom_eq_iff hg hπ u _).2 ⟨e.toHom.zero_constantCoeff, h₁, h⟩).symm

/-- `[1]_(f, g)` is the unique strict isomorphism `F_g → F_f` of formal modules: the only strict
isomorphism of formal group laws carrying the formal module structure of `F_g` to that of
`F_f`. -/
theorem eq_formalGroupIso_one (e : FormalGroupIso (hg.formalGroup hπ) (hf.formalGroup hπ))
    [e.IsStrict] (h : (hg.formalModule hπ).conj e = hf.formalModule hπ) :
    e = hf.formalGroupIso hg hπ 1 := by
  refine (hf.eq_formalGroupIso_iff hg hπ e 1).2 ⟨FormalGroupIso.IsStrict.coeff_one, ?_⟩
  have hπe := congrArg FormalGroupHom.toPowerSeries ((FormalModule.eq_conj_iff _ _ _).1 h.symm π)
  simpa only [FormalGroupHom.comp_toPowerSeries, formalModule_act_uniformizer] using hπe.symm

/-- `[u]_(f, g)` carries the formal module structure of `F_g` to that of `F_f`. -/
@[simp]
theorem formalModule_conj_formalGroupIso (u : Oˣ) :
    (hg.formalModule hπ).conj (hf.formalGroupIso hg hπ u) = hf.formalModule hπ :=
  ((FormalModule.eq_conj_iff _ _ _).2 fun a ↦ by
    rw [formalGroupIso_toHom]
    exact (hf.formalModuleHom hg hπ u).comp_act a).symm

/-- `[1]_(f, f)` is the identity. -/
@[simp]
theorem formalGroupIso_self_one : hf.formalGroupIso hf hπ 1 = FormalGroupIso.refl _ := by
  ext : 1
  simp

/-- The inverse of `[u]_(f, g)` is `[u⁻¹]_(g, f)`. -/
@[simp]
theorem formalGroupIso_symm (u : Oˣ) :
    (hf.formalGroupIso hg hπ u).symm = hg.formalGroupIso hf hπ u⁻¹ := by
  ext : 1
  simp

include hg hh in
/-- `[u]_(f, g) ∘ [v]_(g, h) = [u v]_(f, h)`. -/
@[simp]
theorem formalGroupIso_trans_formalGroupIso (u v : Oˣ) :
    (hg.formalGroupIso hh hπ v).trans (hf.formalGroupIso hg hπ u) =
      hf.formalGroupIso hh hπ (u * v) := by
  ext : 1
  simpa only [FormalGroupIso.trans_toHom, formalGroupIso_toHom,
    FormalModule.Hom.comp_toFormalGroupHom, Units.val_mul] using
    congrArg FormalModule.Hom.toFormalGroupHom
      (hf.formalModuleHom_comp_formalModuleHom hg hh hπ u v)

section BaseChange

variable {O' : Type*} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  (φ : O →+* O')
  (hf' : IsLubinTateSeries (φ π) (Nat.card (ResidueField O')) (f.map φ))
  (hπ' : Irreducible (φ π))

/-- Base change of the Lubin–Tate law along `φ : O → O'`, when `φ π` is a uniformizer of `O'` and
the image series is Lubin–Tate for it. -/
theorem map_formalGroup : (hf.formalGroup hπ).map φ = hf'.formalGroup hπ' := by
  apply (hf'.eq_formalGroup_iff hπ' _).2
  exact ⟨((hf.formalModule hπ).act π).map φ, by simp⟩

include hg in
/-- Base change of `[a]_(f, g)` along `φ : O → O'`, when `φ π` is a uniformizer of `O'` and the
image of `f` is Lubin–Tate for it. By `TauCeti.IsLubinTateSeries.map_of_irreducible`, so is the
image of `g`. The image of `[a]_(f, g)` is `[φ a]_(f', g')` for the images `f'` and `g'`. -/
theorem map_formalModuleHom_toPowerSeries (a : O) :
    (hf.formalModuleHom hg hπ a).toPowerSeries.map φ =
      (hf'.formalModuleHom (hg.map_of_irreducible hπ φ hf hf')
        hπ' (φ a)).toPowerSeries := by
  have hg' := hg.map_of_irreducible hπ φ hf hf'
  have h := (hf.isLubinTateInterpolant_formalModuleHom hg hπ a).map φ hg.constantCoeff_eq_zero
  rw [← PowerSeries.map_eq_mvPowerSeries_map] at h
  exact h.unique hf' hg' hπ' (hf'.isLubinTateInterpolant_formalModuleHom hg' hπ' (φ a))

/-- Base change of the scalar series for `a` along `φ : O → O'`, when `φ π` is a uniformizer of
`O'` and the image of `f` is Lubin–Tate for it: it is the scalar series for `φ a`. -/
theorem map_formalModule_act (a : O) :
    ((hf.formalModule hπ).act a).toPowerSeries.map φ =
      ((hf'.formalModule hπ').act (φ a)).toPowerSeries := by
  simpa only [formalModuleHom_self_toFormalGroupHom] using
    hf.map_formalModuleHom_toPowerSeries hf hπ φ hf' hπ' a

include hg in
/-- The comparison `[u]_(f, g)` of Lubin–Tate laws commutes with coefficient base change along `φ`
when `φ π` is a uniformizer and `f.map φ` is Lubin–Tate for it. The canonical isomorphisms
between equal laws identify the endpoints. This includes the strict comparison at `u = 1`. -/
theorem map_formalGroupIso (u : Oˣ) :
    (hf.formalGroupIso hg hπ u).map φ =
      (FormalGroupIso.ofEq (hg.map_formalGroup hπ φ
        (hg.map_of_irreducible hπ φ hf hf') hπ')).trans
        ((hf'.formalGroupIso (hg.map_of_irreducible hπ φ hf hf')
          hπ' (Units.map φ u)).trans
          (FormalGroupIso.ofEq (hf.map_formalGroup hπ φ hf' hπ').symm)) := by
  apply FormalGroupIso.ext
  apply FormalGroupHom.ext
  simp only [FormalGroupIso.trans_toHom, FormalGroupHom.comp_toPowerSeries,
    FormalGroupIso.ofEq_toHom_toPowerSeries, PowerSeries.X_subst,
    PowerSeries.subst_X, FormalGroupHom.hasSubst]
  simpa only [FormalGroupIso.map_toHom, formalGroupIso_toHom, FormalGroupHom.map_toPowerSeries,
    Units.coe_map, MonoidHom.coe_ofClass] using
    hf.map_formalModuleHom_toPowerSeries hg hπ φ hf' hπ' (u : O)

end BaseChange

end TauCeti.IsLubinTateSeries

namespace TauCeti

open IsLocalRing

/-- The Lubin–Tate theorem. A Lubin–Tate series `f` for a uniformizer `π` determines a formal
group law with a formal module structure on which `π` acts by `f`. It is the unique formal group
law admitting `f` as an endomorphism. -/
theorem exists_formalModule_of_isLubinTateSeries {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) {f : PowerSeries O}
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f) :
    ∃ (F : FormalGroup O) (ρ : FormalModule O F), (ρ.act π).toPowerSeries = f ∧
      ∀ (G : FormalGroup O) (φ : FormalGroupHom G G), φ.toPowerSeries = f → G = F :=
  ⟨hf.formalGroup hπ, hf.formalModule hπ, hf.formalModule_act_uniformizer hπ,
    fun G φ h ↦ (hf.eq_formalGroup_iff hπ G).2 ⟨φ, h⟩⟩

open Polynomial in
/-- Multiplication by a natural number `n` on the Lubin–Tate module of `(X + 1) ^ k - 1` is
`(X + 1) ^ n - 1`, for every `k` for which `(X + 1) ^ k - 1` is a Lubin–Tate series. -/
theorem IsLubinTateSeries.formalModule_act_natCast_of_X_add_one_pow_sub_one {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {π : O} {k : ℕ} (hπ : Irreducible π)
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O))
      (((X + 1) ^ k - 1 : O[X]) : PowerSeries O)) (n : ℕ) :
    ((hf.formalModule hπ).act (n : O)).toPowerSeries =
      (((X + 1) ^ n - 1 : O[X]) : PowerSeries O) := by
  have h₀ (j : ℕ) : (((X + 1) ^ j - 1 : O[X]) : PowerSeries O).constantCoeff = 0 := by
    simp
  refine (hf.formalModule_act_eq_iff hπ _ _).mpr ⟨h₀ n, ?_, ?_⟩
  · rw [coeff_coe, coeff_sub, coeff_X_add_one_pow]
    simp [Polynomial.coeff_one]
  · -- Both composites are `(X + 1) ^ (k * n) - 1`.
    rw [PowerSeries.subst_coe (.of_constantCoeff_zero' (h₀ n)),
      PowerSeries.subst_coe (.of_constantCoeff_zero' (h₀ k))]
    simp [← pow_mul, mul_comm]

open Polynomial in
/-- For a Lubin–Tate polynomial `f` for a uniformizer `π`, multiplication by `π ^ k` on the
Lubin–Tate formal module is the `k`-th iterate of `f`. -/
theorem IsLubinTatePolynomial.formalModule_act_uniformizer_pow {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) {f : O[X]}
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f) (k : ℕ) :
    ((hf.isLubinTateSeries.formalModule hπ).act (π ^ k)).toPowerSeries =
      ((f.comp^[k] X : O[X]) : PowerSeries O) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : PowerSeries.HasSubst ((f.comp^[k] X : O[X]) : PowerSeries O) :=
      .of_constantCoeff_zero' (by
        simpa [coeff_zero_eq_eval_zero] using hf.aeval_zero_iterate (B := O) k)
    rw [pow_succ', FormalModule.act_mul_toPowerSeries, ih,
      IsLubinTateSeries.formalModule_act_uniformizer, PowerSeries.subst_coe hk,
      Function.iterate_succ_apply', comp_eq_aeval]
    simpa [coeToPowerSeries.algHom_apply] using
      aeval_algHom_apply (coeToPowerSeries.algHom (R := O) O) (f.comp^[k] X) f

end TauCeti
