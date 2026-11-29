/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.Interpolation
public import TauCeti.RingTheory.FormalGroup.Module.Basic
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution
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
`F_g → F_f` commuting with `f` and `g`. So up to a unique strict isomorphism the Lubin–Tate formal
module depends only on `π`, not on the chosen series.

We use `TauCeti.exists_lubinTate_interpolation`. Composition of its solutions corresponds on
linear terms to matrix multiplication. In particular the two ternary series in the associative
law both interpolate the sum of the three variables.

## Main definitions

* `TauCeti.IsLubinTateSeries.formalGroup`: the Lubin–Tate formal group law `F_f`.
* `TauCeti.IsLubinTateSeries.formalModule`: its formal `O`-module structure.
* `TauCeti.IsLubinTateSeries.formalModuleHom`: the homomorphism `[a]_(f, g) : F_g → F_f`.
* `TauCeti.IsLubinTateSeries.formalGroupIso`: the isomorphism `[u]_(f, g) : F_g → F_f` of a unit.

## Main results

* `TauCeti.exists_formalModule_of_isLubinTateSeries`: the Lubin–Tate theorem.
* `TauCeti.IsLubinTateSeries.eq_formalModuleHom`: every homomorphism of formal modules
  `F_g → F_f` is `[a]_(f, g)` for its linear coefficient `a`.
* `TauCeti.IsLubinTateSeries.formalModuleHom_comp_formalModuleHom` and
  `TauCeti.IsLubinTateSeries.formalModuleHom_add`: composition and addition of the `[a]_(f, g)`.
* `TauCeti.IsLubinTateSeries.eq_formalGroupIso_one`: `[1]_(f, g)` is the unique strict
  isomorphism `F_g → F_f` commuting with `f` and `g`.
* `TauCeti.IsLubinTateSeries.formalModule_conj_formalGroupIso`: `[u]_(f, g)` is an isomorphism of
  formal modules.
* `TauCeti.IsLubinTateSeries.map_formalModuleHom`: the construction commutes with base change.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §1, Theorem 1 and the paragraph following it.
-/

public section

noncomputable section

namespace TauCeti.IsLubinTateSeries

open MvPowerSeries IsLocalRing

variable {O σ τ : Type*} [CommRing O]

/-- A solution of the interpolation problem `f ∘ H = H ∘ g` for the linear form `a`. -/
private structure Solution (f g : PowerSeries O) (a : σ → O) (H : MvPowerSeries σ O) : Prop where
  const : constantCoeff H = 0
  linear (i : σ) : coeff (Finsupp.single i 1) H = a i
  intertwine : f.subst H = H.subst fun i ↦ g.toMvPowerSeries i

private theorem solution_X [DecidableEq σ] {f : PowerSeries O}
    (hf : f.constantCoeff = 0) (i : σ) :
    Solution f f (fun j ↦ if j = i then 1 else 0) (X i) :=
  ⟨constantCoeff_X i, fun j ↦ coeff_index_single_X i j, by
    rw [subst_X (.toMvPowerSeries hf), PowerSeries.toMvPowerSeries_eq_subst]⟩

private theorem Solution.comp [Fintype σ] {f g h : PowerSeries O}
    (hg : g.constantCoeff = 0) (hh : h.constantCoeff = 0) {a : σ → O}
    {H : MvPowerSeries σ O} (hH : Solution f g a H)
    {b : σ → τ → O} {G : σ → MvPowerSeries τ O} (hG : ∀ i, Solution g h (b i) (G i)) :
    Solution f h (fun j ↦ ∑ i, a i * b i j) (H.subst G) := by
  have hG₀ := fun i ↦ (hG i).const
  have hs := hasSubst_of_constantCoeff_zero hG₀
  refine ⟨constantCoeff_subst_eq_zero hs hG₀ hH.const, fun j ↦ ?_, ?_⟩
  · have hd := congrArg constantCoeff (pderiv_subst hs H j)
    simp only [map_sum, map_mul, constantCoeff_subst_of_constantCoeff_zero hs hG₀,
      Algebra.algebraMap_self_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv,
      zero_add, Finsupp.zero_apply, Nat.cast_zero, mul_one, hH.linear,
      (hG _).linear] at hd
    exact hd
  · rw [← subst_powerSeriesSubst hs (.of_constantCoeff_zero hH.const), hH.intertwine,
      subst_comp_subst_apply (.toMvPowerSeries hg) hs,
      subst_comp_subst_apply hs (.toMvPowerSeries hh)]
    congr 1
    funext i
    rw [PowerSeries.subst_toMvPowerSeries hs, (hG i).intertwine]

private theorem Solution.pair {f g : PowerSeries O} (hf : f.constantCoeff = 0)
    (hg : g.constantCoeff = 0) {F : MvPowerSeries (Fin 2) O} (hF : Solution f f (fun _ ↦ 1) F)
    {a b : τ → O} {x y : MvPowerSeries τ O} (hx : Solution f g a x) (hy : Solution f g b y) :
    Solution f g (fun j ↦ a j + b j) (F.subst ![x, y]) := by
  have h : ∀ i : Fin 2, Solution f g (![a, b] i) (![x, y] i) :=
    Fin.forall_fin_two.mpr ⟨hx, hy⟩
  simpa [Fin.sum_univ_two] using hF.comp hf hg h

private theorem Solution.unary {f g h : PowerSeries O} (hg : g.constantCoeff = 0)
    (hh : h.constantCoeff = 0) {a : O} {u : PowerSeries O} (hu : Solution f g (fun _ : Unit ↦ a) u)
    {b : τ → O} {x : MvPowerSeries τ O} (hx : Solution g h b x) :
    Solution f h (fun j ↦ a * b j) (u.subst x) := by
  simpa [PowerSeries.subst_def] using hu.comp hg hh (fun _ ↦ hx)

variable [IsDomain O] [IsDiscreteValuationRing O]
variable {π : O} {f g h : PowerSeries O}
variable (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)
  (hh : IsLubinTateSeries π (Nat.card (ResidueField O)) h) (hπ : Irreducible π)

include hf hπ

include hg in
private theorem existsUnique_solution [Finite σ] (a : σ → O) :
    ∃! H, Solution f g a H := by
  have : Finite (ResidueField O) := Nat.finite_of_card_ne_zero hf.exponent_ne_zero
  obtain ⟨H, h, hu, _⟩ := exists_lubinTate_interpolation hπ hf hg (FractionRing O) a
  simp only [← PowerSeries.toMvPowerSeries_eq_subst] at h hu
  exact ⟨H, ⟨h.1, h.2.1, h.2.2⟩, fun G hG ↦ hu G hG.const hG.linear hG.intertwine⟩

include hg in
private def interpolant [Finite σ] (a : σ → O) : MvPowerSeries σ O :=
  (existsUnique_solution hf hg hπ a).choose

include hg in
private theorem solution_interpolant [Finite σ] (a : σ → O) :
    Solution f g a (interpolant hf hg hπ a) :=
  (existsUnique_solution hf hg hπ a).choose_spec.1

include hg in
private theorem Solution.eq [Finite σ] {a : σ → O} {H G : MvPowerSeries σ O}
    (hH : Solution f g a H) (hG : Solution f g a G) : H = G :=
  (existsUnique_solution hf hg hπ a).unique hH hG

/-- The formal group law determined by a Lubin–Tate series for a uniformizer. -/
def formalGroup : FormalGroup O where
  toPowerSeries := interpolant hf hf hπ (fun _ ↦ 1)
  zero_constantCoeff := (solution_interpolant hf hf hπ _).const
  lin_coeff_X := (solution_interpolant hf hf hπ _).linear 0
  lin_coeff_Y := (solution_interpolant hf hf hπ _).linear 1
  assoc := by
    have h₀ := hf.constantCoeff_eq_zero
    have h := solution_interpolant hf hf hπ (fun _ : Fin 2 ↦ 1)
    have x := solution_X h₀ (σ := Fin 3)
    apply Solution.eq hf hf hπ (h.pair h₀ h₀ (h.pair h₀ h₀ (x 0) (x 1)) (x 2))
    simpa only [add_assoc] using h.pair h₀ h₀ (x 0) (h.pair h₀ h₀ (x 1) (x 2))

private theorem solution_formalGroup :
    Solution f f (fun _ ↦ 1) (hf.formalGroup hπ).toPowerSeries :=
  solution_interpolant hf hf hπ _

instance : (hf.formalGroup hπ).IsComm where
  comm := by
    have h₀ := hf.constantCoeff_eq_zero
    have h := solution_formalGroup hf hπ
    have x := solution_X h₀ (σ := Fin 2)
    apply Solution.eq hf hf hπ h
    convert h.pair h₀ h₀ (x 1) (x 0) using 1
    funext i
    fin_cases i <;> simp

/-- The interpolation solution with linear coefficient `a`, as a homomorphism `F_g → F_f`. -/
private def hom (a : O) : FormalGroupHom (hg.formalGroup hπ) (hf.formalGroup hπ) where
  toPowerSeries := interpolant hf hg hπ (fun _ : Unit ↦ a)
  zero_constantCoeff := (solution_interpolant hf hg hπ _).const
  hom := by
    have hf₀ := hf.constantCoeff_eq_zero
    have hg₀ := hg.constantCoeff_eq_zero
    have u := solution_interpolant hf hg hπ (fun _ : Unit ↦ a)
    have x := solution_X hg₀ (σ := Fin 2)
    apply Solution.eq hf hg hπ (u.unary hg₀ hg₀ (solution_formalGroup hg hπ))
    simp only [PowerSeries.toMvPowerSeries_eq_subst]
    have hp := (solution_formalGroup hf hπ).pair hf₀ hg₀
      (u.unary hg₀ hg₀ (x 0)) (u.unary hg₀ hg₀ (x 1))
    convert hp using 1
    · funext i
      fin_cases i <;> simp
    · congr 1
      funext i
      fin_cases i <;> rfl

private theorem solution_hom (a : O) :
    Solution f g (fun _ : Unit ↦ a) (hom hf hg hπ a).toPowerSeries :=
  solution_interpolant hf hg hπ _

/-- The formal module on the Lubin–Tate law. Its scalar endomorphisms interpolate `aX`. -/
def formalModule : FormalModule O (hf.formalGroup hπ) where
  isComm := inferInstance
  act := hom hf hf hπ
  coeff_one_act a := (solution_hom hf hf hπ a).linear ()
  act_one := by
    apply FormalGroupHom.ext
    rw [FormalGroupHom.id_toPowerSeries]
    apply Solution.eq hf hf hπ (solution_hom hf hf hπ 1)
    simpa [PowerSeries.X_apply] using solution_X hf.constantCoeff_eq_zero ()
  act_mul a b := by
    apply FormalGroupHom.ext
    rw [FormalGroupHom.comp_toPowerSeries]
    exact Solution.eq hf hf hπ (solution_hom hf hf hπ (a * b))
      ((solution_hom hf hf hπ a).unary hf.constantCoeff_eq_zero hf.constantCoeff_eq_zero
        (solution_hom hf hf hπ b))
  act_add a b :=
    Solution.eq hf hf hπ (solution_hom hf hf hπ (a + b))
      ((solution_formalGroup hf hπ).pair hf.constantCoeff_eq_zero hf.constantCoeff_eq_zero
        (solution_hom hf hf hπ a) (solution_hom hf hf hπ b))

private theorem solution_act (a : O) :
    Solution f f (fun _ : Unit ↦ a) ((hf.formalModule hπ).act a).toPowerSeries :=
  solution_hom hf hf hπ a

/-! ### Homomorphisms between Lubin–Tate modules -/

/-- The homomorphism of formal modules `[a]_(f, g) : F_g → F_f` between the Lubin–Tate modules of
two Lubin–Tate series for the same uniformizer: the unique series with zero constant term and
linear coefficient `a` satisfying `f ∘ [a]_(f, g) = [a]_(f, g) ∘ g`. -/
def formalModuleHom (a : O) : FormalModule.Hom (hg.formalModule hπ) (hf.formalModule hπ) where
  toFormalGroupHom := hom hf hg hπ a
  comp_act b := by
    have hf₀ := hf.constantCoeff_eq_zero
    have hg₀ := hg.constantCoeff_eq_zero
    apply FormalGroupHom.ext
    simp only [FormalGroupHom.comp_toPowerSeries]
    apply Solution.eq hf hg hπ ((solution_hom hf hg hπ a).unary hg₀ hg₀ (solution_hom hg hg hπ b))
    simpa only [mul_comm b a] using
      (solution_act hf hπ b).unary hf₀ hg₀ (solution_hom hf hg hπ a)

/-- `[a]_(f, f)` is the action `[a]_f` of the Lubin–Tate module of `f`. -/
@[simp]
theorem formalModuleHom_self_toFormalGroupHom (a : O) :
    (hf.formalModuleHom hf hπ a).toFormalGroupHom = (hf.formalModule hπ).act a := (rfl)

/-- The series `[a]_(f, g)` is characterized by its tangent coefficient and the functional
equation `f ∘ [a]_(f, g) = [a]_(f, g) ∘ g` among series fixing the origin. -/
theorem formalModuleHom_eq_iff (a : O) (u : PowerSeries O) :
    (hf.formalModuleHom hg hπ a).toPowerSeries = u ↔
      u.constantCoeff = 0 ∧ u.coeff 1 = a ∧ f.subst u = u.subst g := by
  have hu : Solution f g (fun _ : Unit ↦ a) (hf.formalModuleHom hg hπ a).toPowerSeries :=
    solution_hom hf hg hπ a
  have hx (i : Unit) : g.toMvPowerSeries i = g := by
    cases i
    rw [PowerSeries.toMvPowerSeries_eq_subst, ← PowerSeries.X_apply, PowerSeries.X_subst]
  constructor
  · rintro rfl
    exact ⟨hu.const, hu.linear (), by simpa only [hx, ← PowerSeries.subst_def] using hu.intertwine⟩
  · rintro ⟨h₀, h₁, h⟩
    apply Solution.eq hf hg hπ hu
    exact ⟨h₀, fun _ ↦ h₁, by simpa only [hx, ← PowerSeries.subst_def] using h⟩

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
  rw [FormalModule.Hom.comp_toFormalGroupHom, FormalGroupHom.comp_toPowerSeries]
  exact Solution.eq hf hh hπ ((solution_hom hf hg hπ a).unary hg.constantCoeff_eq_zero
    hh.constantCoeff_eq_zero (solution_hom hg hh hπ b)) (solution_hom hf hh hπ (a * b))

/-- `F_f([a]_(f, g), [b]_(f, g)) = [a + b]_(f, g)`. -/
theorem formalModuleHom_add (a b : O) :
    (hf.formalModuleHom hg hπ (a + b)).toPowerSeries =
      subst ![(hf.formalModuleHom hg hπ a).toPowerSeries,
        (hf.formalModuleHom hg hπ b).toPowerSeries] (hf.formalGroup hπ).toPowerSeries :=
  Solution.eq hf hg hπ (solution_hom hf hg hπ (a + b))
    ((solution_formalGroup hf hπ).pair hf.constantCoeff_eq_zero hg.constantCoeff_eq_zero
      (solution_hom hf hg hπ a) (solution_hom hf hg hπ b))

/-- `[0]_(f, g) = 0`. -/
@[simp]
theorem formalModuleHom_zero : (hf.formalModuleHom hg hπ 0).toPowerSeries = 0 :=
  (hf.formalModuleHom_eq_iff hg hπ 0 0).2 ⟨map_zero _, map_zero _, by
    rw [PowerSeries.subst_zero_of_constantCoeff_zero hf.constantCoeff_eq_zero,
      PowerSeries.subst_zero]⟩

/-! ### The scalar action -/

/-- The scalar series for `a` is characterized by its tangent coefficient and commutation
with `f` among series fixing the origin. -/
theorem formalModule_act_eq_iff (a : O) (u : PowerSeries O) :
    ((hf.formalModule hπ).act a).toPowerSeries = u ↔
      u.constantCoeff = 0 ∧ u.coeff 1 = a ∧ f.subst u = u.subst f :=
  hf.formalModuleHom_eq_iff hf hπ a u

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
  apply Solution.eq hf hf hπ _ (solution_formalGroup hf hπ)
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

/-- On the special fibre multiplication by `π ^ m` is the power map `X ↦ X ^ (q ^ m)`,
where `q` is the residue cardinality. -/
@[simp]
theorem map_residue_formalModule_act_uniformizer_pow (m : ℕ) :
    ((hf.formalModule hπ).act (π ^ m)).toPowerSeries.map (residue O) =
      PowerSeries.X ^ (Nat.card (ResidueField O) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, FormalModule.act_mul, ← FormalGroupHom.map_toPowerSeries,
      FormalGroupHom.map_comp, FormalGroupHom.comp_toPowerSeries]
    simp only [FormalGroupHom.map_toPowerSeries, hf.formalModule_act_uniformizer,
      hf.map_residue, ih]
    have hs : PowerSeries.HasSubst ((PowerSeries.X : PowerSeries (ResidueField O)) ^
        Nat.card (ResidueField O)) := .X_pow hf.exponent_ne_zero
    rw [PowerSeries.subst_pow hs, PowerSeries.subst_X hs, ← pow_mul, pow_succ']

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

/-- For a unit `u`, the isomorphism `[u]_(f, g) : F_g → F_f`, with inverse `[u⁻¹]_(g, f)`. For
`u = 1` this is the strict comparison of the Lubin–Tate laws of `f` and `g`. -/
def formalGroupIso (u : Oˣ) : FormalGroupIso (hg.formalGroup hπ) (hf.formalGroup hπ) :=
  .ofSubstEqX (hf.formalModuleHom hg hπ u).toFormalGroupHom
    (hg.formalModuleHom hf hπ ↑u⁻¹).toFormalGroupHom
    (by
      rw [← FormalGroupHom.comp_toPowerSeries, ← FormalModule.Hom.comp_toFormalGroupHom,
        formalModuleHom_comp_formalModuleHom hf hg hf, Units.mul_inv,
        formalModuleHom_self_toFormalGroupHom, FormalModule.act_one,
        FormalGroupHom.id_toPowerSeries])
    (by
      rw [← FormalGroupHom.comp_toPowerSeries, ← FormalModule.Hom.comp_toFormalGroupHom,
        formalModuleHom_comp_formalModuleHom hg hf hg, Units.inv_mul,
        formalModuleHom_self_toFormalGroupHom, FormalModule.act_one,
        FormalGroupHom.id_toPowerSeries])

@[simp]
theorem formalGroupIso_toHom (u : Oˣ) :
    (hf.formalGroupIso hg hπ u).toHom = (hf.formalModuleHom hg hπ u).toFormalGroupHom :=
  FormalGroupIso.ofSubstEqX_toHom _ _ _ _

@[simp]
theorem formalGroupIso_invHom (u : Oˣ) :
    (hf.formalGroupIso hg hπ u).invHom = (hg.formalModuleHom hf hπ ↑u⁻¹).toFormalGroupHom :=
  FormalGroupIso.ofSubstEqX_invHom _ _ _ _

/-- The isomorphism `[u]_(f, g)` is strict exactly when `u = 1`. -/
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

/-- `[1]_(f, g)` is the unique strict isomorphism `F_g → F_f` intertwining `g` with `f`. -/
theorem eq_formalGroupIso_one (e : FormalGroupIso (hg.formalGroup hπ) (hf.formalGroup hπ))
    [e.IsStrict] (h : f.subst e.toHom.toPowerSeries = e.toHom.toPowerSeries.subst g) :
    e = hf.formalGroupIso hg hπ 1 :=
  (hf.eq_formalGroupIso_iff hg hπ e 1).2 ⟨FormalGroupIso.IsStrict.coeff_one, h⟩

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
  rw [FormalGroupIso.trans_toHom, formalGroupIso_toHom, formalGroupIso_toHom,
    ← FormalModule.Hom.comp_toFormalGroupHom, formalModuleHom_comp_formalModuleHom,
    formalGroupIso_toHom, Units.val_mul]

section BaseChange

variable {O' : Type*} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  (φ : O →+* O')
  (hf' : IsLubinTateSeries (φ π) (Nat.card (ResidueField O')) (f.map φ))
  (hg' : IsLubinTateSeries (φ π) (Nat.card (ResidueField O')) (g.map φ))
  (hπ' : Irreducible (φ π))

/-- Base change of the Lubin–Tate law when the image series is Lubin–Tate for the
image uniformizer. -/
theorem map_formalGroup : (hf.formalGroup hπ).map φ = hf'.formalGroup hπ' := by
  apply (hf'.eq_formalGroup_iff hπ' _).2
  exact ⟨((hf.formalModule hπ).act π).map φ, by simp⟩

/-- In the base-changed coordinates, the series `[φ a]_(f', g')` is the image of `[a]_(f, g)`. -/
theorem map_formalModuleHom (a : O) :
    (hf.formalModuleHom hg hπ a).toPowerSeries.map φ =
      (hf'.formalModuleHom hg' hπ' (φ a)).toPowerSeries := by
  let u := (hf.formalModuleHom hg hπ a).toFormalGroupHom
  apply ((hf'.formalModuleHom_eq_iff hg' hπ' (φ a) _).2 ?_).symm
  refine ⟨by simpa only [FormalGroupHom.map_toPowerSeries] using (u.map φ).zero_constantCoeff,
    ?_, ?_⟩
  · simp only [PowerSeries.coeff_map, coeff_one_formalModuleHom]
  · simpa only [FormalGroupHom.map_comp, FormalGroupHom.comp_toPowerSeries,
      FormalGroupHom.map_toPowerSeries, formalModule_act_uniformizer] using
      congrArg (fun v ↦ (v.map φ).toPowerSeries) ((hf.formalModuleHom hg hπ a).comp_act π).symm

/-- In the base-changed coordinate, the scalar series for `φ a` is the image of that for `a`. -/
theorem map_formalModule_act (a : O) :
    ((hf.formalModule hπ).act a).toPowerSeries.map φ =
      ((hf'.formalModule hπ').act (φ a)).toPowerSeries :=
  hf.map_formalModuleHom hf hπ φ hf' hf' hπ' a

/-- In the base-changed coordinates, the comparison `[Units.map φ u]_(f', g')` is the image of
`[u]_(f, g)`. -/
theorem map_formalGroupIso (u : Oˣ) :
    (hf.formalGroupIso hg hπ u).toHom.toPowerSeries.map φ =
      (hf'.formalGroupIso hg' hπ' (Units.map φ u)).toHom.toPowerSeries := by
  simpa using hf.map_formalModuleHom hg hπ φ hf' hg' hπ' u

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

end TauCeti
