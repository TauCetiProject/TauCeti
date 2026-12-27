/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.PurePositiveDefinite
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The unitary dual of a topological group

The unitary dual of a topological group `G` is the set of unitary equivalence classes of
strongly continuous, topologically irreducible unitary representations of `G` on complex Hilbert
spaces. Quantifying over all Hilbert spaces would put this set in a larger universe, so the dual is
realised through functions of positive type instead (Bekka–de la Harpe–Valette, Remark C.4.13).

`TauCeti.UnitaryDual G` is the quotient of the set of pure functions of positive type, the extreme
points of the convex set `P₁(G)` of continuous normalized functions of positive type, by the
relation identifying `φ` and `ψ` when their GNS representations are unitarily equivalent. It lives
in the universe of `G`. On a group with separately continuous multiplication the pure functions
are exactly the functions in `P₁(G)` whose GNS representation is topologically irreducible
(`Matrix.PosSemidef.mem_extremePoints_positiveTypeOne_iff`).

Let `π` be a strongly continuous, topologically irreducible unitary representation on a complex
Hilbert space `H`, in any universe. Every nonzero vector of `π` is cyclic, so by uniqueness of the
GNS construction the GNS representation of the coefficient `g ↦ ⟪v, π g v⟫` of a unit vector `v`
is unitarily equivalent to `π`. Hence the class of this coefficient does not depend on `v`; it is
the class `[π]` of `π` in the unitary dual, and `[π] = [ρ]` exactly when `π` and `ρ` are
unitarily equivalent. Conversely, when multiplication on `G` is separately continuous, every class
is the class of the GNS representation of any of its representatives.

## Main declarations

* `TauCeti.UnitaryDual`: the unitary dual, with `TauCeti.UnitaryDual.mk` the class of a pure
  function of positive type and `TauCeti.UnitaryDual.mk_eq_mk_iff`, and
  `TauCeti.UnitaryDual.lift`: functions on the dual from invariant functions of pure functions
  of positive type (`TauCeti.UnitaryDual.lift_mk`).
* `TauCeti.UnitaryDual.ofRep`: the class `[π]` of an irreducible representation, with
  `TauCeti.UnitaryDual.mk_eq_ofRep`: it is the class of the coefficient of any unit vector.
* `TauCeti.UnitaryDual.ofRep_eq_ofRep_iff`: `[π] = [ρ]` if and only if `π` and `ρ` are unitarily
  equivalent.
* `TauCeti.UnitaryDual.rep`: a representative representation of each class, with
  `TauCeti.UnitaryDual.ofRep_rep`.
* `TauCeti.UnitaryDual.trivial`: the class of the trivial representation
  (`TauCeti.UnitaryDual.ofRep_trivial`), the class of the constant function `1`
  (`TauCeti.UnitaryDual.trivial_eq_mk_one`).

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Remark C.4.13 and §F.2.
-/

public section

noncomputable section

open InnerProductSpace
open scoped ComplexOrder

namespace TauCeti

universe u v w

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The relation on pure functions of positive type identifying two functions when their GNS
representations are unitarily equivalent. -/
private def UnitaryDual.setoid : Setoid (Set.extremePoints ℝ (positiveTypeOne ℂ G)) where
  r φ ψ := (mem_positiveTypeOne.1 φ.property.1).2.1.gnsRepresentation.UnitarilyEquivalent
    (mem_positiveTypeOne.1 ψ.property.1).2.1.gnsRepresentation
  iseqv := ⟨fun _ ↦ .refl _, .symm, .trans⟩

/-- **The unitary dual** of a topological group `G`: the pure functions of positive type,
the extreme points of `P₁(G)`, up to unitary equivalence of their GNS representations. On a group
with separately continuous multiplication, its elements are the unitary equivalence classes of
strongly continuous topologically irreducible unitary representations on complex Hilbert spaces
(`TauCeti.UnitaryDual.ofRep_eq_ofRep_iff` and `TauCeti.UnitaryDual.ofRep_rep`). -/
def UnitaryDual : Type u :=
  Quotient (UnitaryDual.setoid G)

namespace UnitaryDual

variable {G}

/-- The class in the unitary dual of a pure function of positive type. -/
def mk (φ : G → ℂ) (hφ : φ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G)) : UnitaryDual G :=
  Quotient.mk _ ⟨φ, hφ⟩

/-- Two pure functions of positive type have the same class exactly when their GNS
representations are unitarily equivalent. -/
theorem mk_eq_mk_iff {φ ψ : G → ℂ} (hφ : φ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G))
    (hψ : ψ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G)) :
    mk φ hφ = mk ψ hψ ↔
      (mem_positiveTypeOne.1 hφ.1).2.1.gnsRepresentation.UnitarilyEquivalent
        (mem_positiveTypeOne.1 hψ.1).2.1.gnsRepresentation :=
  Quotient.eq

/-- A chosen representative of a class of the unitary dual, a pure function of positive type. -/
def out (x : UnitaryDual G) : G → ℂ :=
  (Quotient.out x : Set.extremePoints ℝ (positiveTypeOne ℂ G)).val

/-- The chosen representative of a class is a pure function of positive type. -/
theorem out_mem_extremePoints (x : UnitaryDual G) :
    x.out ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G) :=
  (Quotient.out x).property

/-- Every class is the class of its chosen representative. -/
@[simp]
theorem mk_out (x : UnitaryDual G) : mk x.out x.out_mem_extremePoints = x :=
  Quotient.out_eq x

/-- Induction principle for the unitary dual: a statement holding for the class of every pure
function of positive type holds for every element. -/
@[elab_as_elim]
theorem induction_on {p : UnitaryDual G → Prop} (x : UnitaryDual G)
    (h : ∀ φ hφ, p (mk φ hφ)) : p x :=
  mk_out x ▸ h _ _

/-- A function of pure functions of positive type that takes the same value on any two functions
whose GNS representations are unitarily equivalent, as a function on the unitary dual. -/
def lift {α : Sort*} (f : ∀ φ : G → ℂ, φ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G) → α)
    (hf : ∀ (φ ψ : G → ℂ) (hφ : φ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G))
      (hψ : ψ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G)),
      (mem_positiveTypeOne.1 hφ.1).2.1.gnsRepresentation.UnitarilyEquivalent
      (mem_positiveTypeOne.1 hψ.1).2.1.gnsRepresentation → f φ hφ = f ψ hψ) :
    UnitaryDual G → α :=
  Quotient.lift (fun φ ↦ f φ.val φ.property) fun φ ψ ↦ hf φ.val ψ.val φ.property ψ.property

/-- The value of a lifted function on the class of a pure function of positive type. -/
@[simp]
theorem lift_mk {α : Sort*} (f : ∀ φ : G → ℂ, φ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G) → α)
    (hf : ∀ (φ ψ : G → ℂ) (hφ : φ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G))
      (hψ : ψ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G)),
      (mem_positiveTypeOne.1 hφ.1).2.1.gnsRepresentation.UnitarilyEquivalent
      (mem_positiveTypeOne.1 hψ.1).2.1.gnsRepresentation → f φ hφ = f ψ hψ)
    {φ : G → ℂ} (hφ : φ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G)) :
    lift f hf (mk φ hφ) = f φ hφ :=
  (rfl)

/-- The unitary dual of a trivial group has at most one element: the only function in `P₁(G)` is
the constant function `1`. -/
instance [Subsingleton G] : Subsingleton (UnitaryDual G) := by
  refine ⟨fun x y ↦ x.induction_on fun φ hφ ↦ y.induction_on fun ψ hψ ↦ ?_⟩
  have hφψ : φ = ψ := funext fun g ↦ by
    rw [Subsingleton.elim g 1, (mem_positiveTypeOne.1 hφ.1).2.2,
      (mem_positiveTypeOne.1 hψ.1).2.2]
  subst hφψ
  rfl

section OfRep

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : ContRepresentation ℂ G H}
variable {H' : Type w} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {ρ : ContRepresentation ℂ G H'}

/-- The coefficient of a unit vector of a strongly continuous topologically irreducible unitary
representation is a pure function of positive type. -/
private theorem inner_apply_mem_extremePoints (hπ : π.IsUnitary)
    (hc : ∀ v, Continuous fun g ↦ π g v)
    (hirr : π.IsTopologicallyIrreducible) {v : H} (hv : ‖v‖ = 1) :
    (fun g ↦ ⟪v, π g v⟫_ℂ) ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G) :=
  hirr.mem_extremePoints_positiveTypeOne hπ hv (continuous_const.inner (hc v))

omit [TopologicalSpace G] [CompleteSpace H] in
/-- A topologically irreducible representation on a normed space has a unit vector. -/
private theorem exists_norm_eq_one (hirr : π.IsTopologicallyIrreducible) : ∃ v : H, ‖v‖ = 1 :=
  have := hirr.nontrivial
  exists_norm_eq H zero_le_one

/-- The class `[π]` in the unitary dual of a strongly continuous topologically irreducible unitary
representation `π` on a complex Hilbert space: the class of the coefficient `g ↦ ⟪v, π g v⟫` of a
unit vector `v`, which does not depend on `v` (`TauCeti.UnitaryDual.mk_eq_ofRep`). -/
def ofRep (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hc : ∀ v, Continuous fun g ↦ π g v)
    (hirr : π.IsTopologicallyIrreducible) : UnitaryDual G :=
  mk _ (inner_apply_mem_extremePoints hπ hc hirr (exists_norm_eq_one hirr).choose_spec)

/-- **The class `[π]` does not depend on the unit vector.** For every unit vector `v`, the class
of the coefficient `φ = (g ↦ ⟪v, π g v⟫)` is `[π]`. -/
theorem mk_eq_ofRep (hπ : π.IsUnitary) (hc : ∀ v, Continuous fun g ↦ π g v)
    (hirr : π.IsTopologicallyIrreducible) {v : H} (hv : ‖v‖ = 1) {φ : G → ℂ}
    (hφv : ∀ g, ⟪v, π g v⟫_ℂ = φ g) (hφ : φ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G)) :
    mk φ hφ = ofRep π hπ hc hirr := by
  have hv0 (w : H) (hw : ‖w‖ = 1) : w ≠ 0 := by rintro rfl; simp at hw
  refine (mk_eq_mk_iff _ _).2 ?_
  exact (hirr.unitarilyEquivalent_gnsRepresentation hπ (hv0 v hv) hφv _).trans
    (hirr.unitarilyEquivalent_gnsRepresentation hπ
      (hv0 _ (exists_norm_eq_one hirr).choose_spec) (fun _ ↦ rfl) _).symm

/-- **Classes in the unitary dual are unitary equivalence classes.** Two strongly continuous
topologically irreducible unitary representations on complex Hilbert spaces, in any universes,
have the same class exactly when they are unitarily equivalent. -/
theorem ofRep_eq_ofRep_iff (hπ : π.IsUnitary) (hπc : ∀ v, Continuous fun g ↦ π g v)
    (hπi : π.IsTopologicallyIrreducible) (hρ : ρ.IsUnitary) (hρc : ∀ v, Continuous fun g ↦ ρ g v)
    (hρi : ρ.IsTopologicallyIrreducible) :
    ofRep π hπ hπc hπi = ofRep ρ hρ hρc hρi ↔ π.UnitarilyEquivalent ρ := by
  obtain ⟨v, hv⟩ := exists_norm_eq_one hπi
  obtain ⟨w, hw⟩ := exists_norm_eq_one hρi
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  rw [← mk_eq_ofRep hπ hπc hπi hv (fun _ ↦ rfl) (inner_apply_mem_extremePoints hπ hπc hπi hv),
    ← mk_eq_ofRep hρ hρc hρi hw (fun _ ↦ rfl) (inner_apply_mem_extremePoints hρ hρc hρi hw),
    mk_eq_mk_iff]
  have hπv := hπi.unitarilyEquivalent_gnsRepresentation hπ hv0 (fun _ ↦ rfl)
    (mem_positiveTypeOne.1 (inner_apply_mem_extremePoints hπ hπc hπi hv).1).2.1
  have hρw := hρi.unitarilyEquivalent_gnsRepresentation hρ hw0 (fun _ ↦ rfl)
    (mem_positiveTypeOne.1 (inner_apply_mem_extremePoints hρ hρc hρi hw).1).2.1
  exact ⟨fun h ↦ (hπv.symm.trans h).trans hρw, fun h ↦ (hπv.trans h).trans hρw.symm⟩

/-- Unitarily equivalent representations have the same class. -/
theorem ofRep_eq_ofRep (hπ : π.IsUnitary) (hπc : ∀ v, Continuous fun g ↦ π g v)
    (hπi : π.IsTopologicallyIrreducible) (h : π.UnitarilyEquivalent ρ) :
    ofRep π hπ hπc hπi =
      ofRep ρ (h.isUnitary_iff.1 hπ) (h.continuous_apply hπc)
        (h.isTopologicallyIrreducible_iff.1 hπi) :=
  (ofRep_eq_ofRep_iff _ _ _ _ _ _).2 h

/-- The class of the GNS representation of a pure function of positive type is the class of the
function. -/
theorem ofRep_gnsRepresentation {φ : G → ℂ}
    (hφ : φ ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G))
    (hp : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef)
    (hc : ∀ v, Continuous fun g ↦ hp.gnsRepresentation g v)
    (hirr : hp.gnsRepresentation.IsTopologicallyIrreducible) :
    ofRep hp.gnsRepresentation hp.isUnitary_gnsRepresentation hc hirr = mk φ hφ :=
  (mk_eq_ofRep _ hc hirr (hp.norm_gnsVector_one (mem_positiveTypeOne.1 hφ.1).2.2)
    hp.inner_gnsVector_one_gnsRepresentation hφ).symm

variable (G) in
/-- The Hilbert space of the representative representation `TauCeti.UnitaryDual.rep x` of a class
`x` of the unitary dual: the GNS space of a representative function. -/
abbrev RepSpace (x : UnitaryDual G) : Type u :=
  (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).2.1.gnsSpace

/-- A representative of a class of the unitary dual: the GNS representation of a representative
pure function of positive type. It is unitary; when multiplication on `G` is separately continuous
it is also strongly continuous and topologically irreducible, and its class is `x`
(`TauCeti.UnitaryDual.ofRep_rep`). -/
def rep (x : UnitaryDual G) : ContRepresentation ℂ G (RepSpace G x) :=
  (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).2.1.gnsRepresentation

/-- The representative of a class is the GNS representation of its chosen representative
function. -/
theorem rep_def (x : UnitaryDual G) :
    rep x = (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).2.1.gnsRepresentation :=
  (rfl)

/-- The chosen representative function of a class is the coefficient of a unit vector of the
representative representation. -/
theorem exists_norm_eq_one_and_inner_rep_eq (x : UnitaryDual G) :
    ∃ v : RepSpace G x, ‖v‖ = 1 ∧ ∀ g, ⟪v, rep x g v⟫_ℂ = x.out g :=
  ⟨_, (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).2.1.norm_gnsVector_one
      (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).2.2,
    (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).2.1.inner_gnsVector_one_gnsRepresentation⟩

/-- The representative of a class of the unitary dual is unitary. -/
theorem isUnitary_rep (x : UnitaryDual G) : (rep x).IsUnitary :=
  (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).2.1.isUnitary_gnsRepresentation

variable (G) in
/-- The class `[1_G]` of the trivial representation of `G` on `ℂ` in the unitary dual. -/
def trivial : UnitaryDual G :=
  ofRep (ContRepresentation.trivial ℂ G ℂ) ContRepresentation.isUnitary_trivial
    (fun _ ↦ continuous_const) ContRepresentation.isTopologicallyIrreducible_trivial_self

instance : Inhabited (UnitaryDual G) :=
  ⟨trivial G⟩

/-- The class of the trivial representation of `G` on `ℂ` is `TauCeti.UnitaryDual.trivial`. -/
@[simp]
theorem ofRep_trivial (hπ : (ContRepresentation.trivial ℂ G ℂ).IsUnitary)
    (hc : ∀ v, Continuous fun g ↦ ContRepresentation.trivial ℂ G ℂ g v)
    (hirr : (ContRepresentation.trivial ℂ G ℂ).IsTopologicallyIrreducible) :
    ofRep (ContRepresentation.trivial ℂ G ℂ) hπ hc hirr = trivial G :=
  (rfl)

/-- A strongly continuous topologically irreducible unitary representation has the class of the
trivial representation exactly when it is unitarily equivalent to the trivial representation of
`G` on `ℂ`. -/
theorem ofRep_eq_trivial_iff (hπ : π.IsUnitary) (hc : ∀ v, Continuous fun g ↦ π g v)
    (hirr : π.IsTopologicallyIrreducible) :
    ofRep π hπ hc hirr = trivial G ↔ π.UnitarilyEquivalent (ContRepresentation.trivial ℂ G ℂ) :=
  ofRep_eq_ofRep_iff _ _ _ _ _ _

/-- The class of the trivial representation is the class of the constant function `1`. -/
theorem trivial_eq_mk_one : trivial G = mk 1 one_mem_extremePoints_positiveTypeOne :=
  (mk_eq_ofRep ContRepresentation.isUnitary_trivial (fun _ ↦ continuous_const)
    ContRepresentation.isTopologicallyIrreducible_trivial_self (v := 1) (by simp) (by simp)
    one_mem_extremePoints_positiveTypeOne).symm

variable [SeparatelyContinuousMul G]

/-- The representative of a class of the unitary dual is strongly continuous. -/
theorem continuous_rep_apply (x : UnitaryDual G) (v : RepSpace G x) :
    Continuous fun g ↦ rep x g v :=
  (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).2.1.continuous_gnsRepresentation_apply
    (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).1.continuousAt v

/-- The representative of a class of the unitary dual is topologically irreducible. -/
theorem isTopologicallyIrreducible_rep (x : UnitaryDual G) : (rep x).IsTopologicallyIrreducible :=
  ((mem_positiveTypeOne.1 x.out_mem_extremePoints.1).2.1.mem_extremePoints_positiveTypeOne_iff
    (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).1
    (mem_positiveTypeOne.1 x.out_mem_extremePoints.1).2.2).1 x.out_mem_extremePoints

/-- **Every class of the unitary dual is the class of its representative.** -/
@[simp]
theorem ofRep_rep (x : UnitaryDual G) :
    ofRep (rep x) (isUnitary_rep x) (continuous_rep_apply x) (isTopologicallyIrreducible_rep x) =
      x := by
  exact (ofRep_gnsRepresentation x.out_mem_extremePoints _ _ _).trans (mk_out x)

/-- The representative of the class of `π` is unitarily equivalent to `π`. -/
theorem unitarilyEquivalent_rep_ofRep (hπ : π.IsUnitary) (hc : ∀ v, Continuous fun g ↦ π g v)
    (hirr : π.IsTopologicallyIrreducible) :
    (rep (ofRep π hπ hc hirr)).UnitarilyEquivalent π :=
  (ofRep_eq_ofRep_iff _ _ _ hπ hc hirr).1 (ofRep_rep _)

/-- A strongly continuous topologically irreducible unitary representation has class `x` exactly
when it is unitarily equivalent to the representative of `x`. -/
theorem ofRep_eq_iff (hπ : π.IsUnitary) (hc : ∀ v, Continuous fun g ↦ π g v)
    (hirr : π.IsTopologicallyIrreducible) (x : UnitaryDual G) :
    ofRep π hπ hc hirr = x ↔ π.UnitarilyEquivalent (rep x) := by
  conv_lhs => rw [← ofRep_rep x]
  exact ofRep_eq_ofRep_iff _ _ _ _ _ _

end OfRep

end UnitaryDual

end TauCeti
