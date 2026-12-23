/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Stabilizer
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.BigOperators
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Representations on functions and averaging with a cutoff function

Let a group `G` act on a type `X` and linearly on a module `A` through `ρ`. Then `G` acts on the
functions `X → A` by translating the argument and acting on the values,
$$(g \cdot \varphi)(x) = \rho(g)\bigl(\varphi(g^{-1} \cdot x)\bigr),$$
the representation `Representation.funLeft ρ X`. For the trivial action on `A` this is the
translation of functions on a `G`-space. Through `Finsupp.lift` it is isomorphic to
`Representation.linHom (Representation.ofMulAction k G X) ρ`; the function model is the one on
which a weight `c : X → k` acts pointwise. A function is invariant exactly when
`φ (g • x) = ρ g (φ x)` for all `g` and `x` (`Representation.mem_invariants_funLeft_iff`): the
invariant functions are the equivariant maps from `X` into `A`, or the sections of the bundle
`X × A → X` that commute with the diagonal action. The value of an invariant function at `x` is
fixed by the stabilizer of `x` (`Representation.stabilizer_le_stabilizer_apply`), and every vector
fixed by the stabilizer is such a value (`Representation.map_proj_invariants_funLeft`). For
`X = G ⧸ H` this is the set-level form of the identification of `Hom_G(k[G ⧸ H], A)` with the
`H`-invariants of `A` (`TauCeti.quotientHomEquivInvariants`).

A function `c : X → k` whose translates sum to one, `∑ᶠ g, c (g • x) = 1` for every `x`, such as
a cutoff function of a proper action of a discrete group, replaces the normalized group sum of a
finite group. The *cutoff average*
$$(Q\varphi)(x) = \sum_{g \in G} c(g \cdot x)\, \rho(g)^{-1}\bigl(\varphi(g \cdot x)\bigr)$$
is a projection onto the invariants (`Representation.isProj_cutoffAverage`). The group `G` need
not be finite and the action need not be faithful; every element of `G` is counted. For a finite
group and the constant function `|G|⁻¹` it is the average over the group, the analogue of
`Representation.averageMap`. The hypothesis on `c` forces each sum to have finitely many nonzero
terms (`hasFiniteSupport_of_finsum_eq_one`).

A monoid `G` also acts on the functions `G → A` by right translation, `(R(y) f)(g) = f (g * y)`
(`Representation.rightTranslation`). No inverse is needed, and the values are not acted on.

For a finite group and a weight `u : X → ℤ` whose translates add up to `c`,
`∑_{g ∈ G} u (g • x) = c` for every `x`, the operator `Ψ` multiplying a function pointwise by `u`
has conjugates adding up to `c`: `∑_g g⁻¹ Ψ g = c`
(`Representation.sum_funLeft_inv_comp_piMap_comp_funLeft`). This is the hypothesis of the
version of Higman's criterion up to `c`. Such weights are characterised in
`TauCeti.MulAction.exists_sum_smul_eq_iff`.

## Main declarations

* `Representation.funLeft ρ X`: the representation of `G` on `X → A`.
* `Representation.funLeft_trivial_apply`: for the trivial representation on `A`, the translation
  of functions.
* `Representation.mem_invariants_funLeft_iff`: the invariant functions.
* `Representation.le_stabilizer_funLeft_trivial_iff`: for the trivial action on the values, the
  subgroups fixing a function are those under which it is invariant.
* `Representation.funLeft_trivial_comp_apply_eq_self`: the same for one element, after
  restriction along a group homomorphism.
* `Representation.map_proj_invariants_funLeft`: the values at `x` of the invariant functions are
  the invariants of the stabilizer of `x`.
* `Representation.rightTranslation k G A`: the representation of `G` on `G → A` by right
  translation.
* `Representation.cutoffAverage`: the average of a function against a function `c` whose
  translates sum to one.
* `Representation.isProj_cutoffAverage`: the cutoff average is a projection onto the invariants.
* `Representation.cutoffAverage_comp`: naturality for pullback along equivariant maps.
* `Representation.sum_funLeft_inv_comp_piMap_comp_funLeft`: the conjugates of multiplication by a
  weight whose translates add up to `c` add up to `c`.

## References

* M. Crainic, *Differentiable and algebroid cohomology, van Est isomorphisms, and characteristic
  classes*, Comment. Math. Helv. **78** (2003), Section 2, for averaging with cutoff functions of
  proper groupoids.
-/

public section

noncomputable section

open Function

namespace Representation

section FunLeft

variable {k G A : Type*} [Semiring k] [Group G] [AddCommMonoid A] [Module k A]
variable (ρ : Representation k G A) (X : Type*) [MulAction G X]

/-- The representation of `G` on functions `X → A` that translates the argument and acts on the
values: `(g • φ) x = ρ g (φ (g⁻¹ • x))`. -/
def funLeft : Representation k G (X → A) where
  toFun g :=
    { toFun φ x := ρ g (φ (g⁻¹ • x))
      map_add' _ _ := by
        ext
        simp
      map_smul' _ _ := by
        ext
        simp }
  map_one' := by
    ext
    simp
  map_mul' _ _ := by
    ext
    simp [mul_smul]

variable {X}

@[simp]
theorem funLeft_apply (g : G) (φ : X → A) (x : X) : ρ.funLeft X g φ x = ρ g (φ (g⁻¹ • x)) :=
  (rfl)

/-- For the trivial representation on `A`, `Representation.funLeft` only translates the argument:
`g • φ = φ ∘ (g⁻¹ • ·)`. -/
theorem funLeft_trivial_apply (g : G) (φ : X → A) :
    (trivial k G A).funLeft X g φ = fun x ↦ φ (g⁻¹ • x) :=
  (rfl)

variable (k) in
/-- For the trivial action on the values, a subgroup `H` fixes `φ : X → A` under translation exactly
when `φ` is `H`-invariant: `φ (h • x) = φ x` for all `h ∈ H` and `x`. -/
theorem le_stabilizer_funLeft_trivial_iff {H : Subgroup G} {φ : X → A} :
    H ≤ ((trivial k G A).funLeft X).stabilizer φ ↔ ∀ h ∈ H, ∀ x, φ (h • x) = φ x := by
  refine ⟨fun hH h hh x ↦ ?_, fun hφ h hh ↦ mem_stabilizer.2 (funext fun x ↦ ?_)⟩
  · simpa using congrFun (mem_stabilizer.1 (hH (inv_mem hh))) x
  · simpa using hφ _ (inv_mem hh) x

variable (k) in
/-- For the trivial action on the values and a group homomorphism `f : H →* G`, the restriction of
the translation representation along `f` fixes `φ : X → A` at every `h` with
`φ (f h • x) = φ x` for all `x`. -/
theorem funLeft_trivial_comp_apply_eq_self {H : Type*} [Group H] (f : H →* G) {h : H}
    {φ : X → A} (hφ : ∀ x, φ (f h • x) = φ x) : ((trivial k G A).funLeft X).comp f h φ = φ :=
  funext fun x ↦ by simpa using (hφ ((f h)⁻¹ • x)).symm

end FunLeft

section RightTranslation

variable (k G A : Type*) [Semiring k] [Monoid G] [AddCommMonoid A] [Module k A]

/-- The representation of `G` on all functions `G → A` by right translation:
`(R(y) f)(g) = f (g * y)`. Mathlib's `TannakaDuality.FiniteGroup.rightRegular` is the case of a
group `G` and `A = k` a commutative ring in the universe of `G`. -/
def rightTranslation : Representation k G (G → A) where
  toFun y := LinearMap.funLeft k A (· * y)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

variable {k G A}

@[simp]
theorem rightTranslation_apply (y : G) (f : G → A) (g : G) :
    rightTranslation k G A y f g = f (g * y) :=
  (rfl)

/-- Right translation by `y` is precomposition with `g ↦ g * y`. -/
theorem rightTranslation_eq_funLeft (y : G) :
    rightTranslation k G A y = LinearMap.funLeft k A (· * y) :=
  (rfl)

end RightTranslation

section CutoffAverage

variable {k G A : Type*} [CommSemiring k] [Group G] [AddCommMonoid A] [Module k A]
variable (ρ : Representation k G A) {X : Type*} [MulAction G X] {c : X → k}

/-- The average `x ↦ ∑ᶠ g, c (g • x) • ρ g⁻¹ (φ (g • x))` of a function `φ : X → A` against a
function `c` whose translates sum to one. It is a projection onto the invariants of
`Representation.funLeft ρ X` (`Representation.isProj_cutoffAverage`). -/
def cutoffAverage (hc : ∀ x, ∑ᶠ g : G, c (g • x) = 1) : (X → A) →ₗ[k] X → A where
  toFun φ x := ∑ᶠ g : G, c (g • x) • ρ g⁻¹ (φ (g • x))
  map_add' φ ψ := by
    ext x
    simp only [Pi.add_apply, map_add, smul_add]
    have hfin : HasFiniteSupport _ := hasFiniteSupport_of_finsum_eq_one (hc x)
    exact finsum_add_distrib (hfin.fun_smul_left _) (hfin.fun_smul_left _)
  map_smul' r φ := by
    ext x
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm _ r]
    have hfin : HasFiniteSupport _ := hasFiniteSupport_of_finsum_eq_one (hc x)
    exact (smul_finsum' r (hfin.fun_smul_left _)).symm

@[simp]
theorem cutoffAverage_apply (hc : ∀ x, ∑ᶠ g : G, c (g • x) = 1) (φ : X → A) (x : X) :
    ρ.cutoffAverage hc φ x = ∑ᶠ g : G, c (g • x) • ρ g⁻¹ (φ (g • x)) :=
  (rfl)

/-- **Naturality of the cutoff average for pullback.** Pulling a function back along an
equivariant map `π : Y → X` commutes with the cutoff average, for the pulled-back weight
`c ∘ π`. -/
theorem cutoffAverage_comp {Y : Type*} [MulAction G Y] (hc : ∀ x, ∑ᶠ g : G, c (g • x) = 1)
    (π : Y →[G] X) (hc' : ∀ y, ∑ᶠ g : G, (c ∘ π) (g • y) = 1) (φ : X → A) :
    ρ.cutoffAverage hc' (φ ∘ π) = ρ.cutoffAverage hc φ ∘ π := by
  ext y
  simp [map_smul]

end CutoffAverage

section Ring

variable {k G A : Type*} [CommRing k] [Group G] [AddCommGroup A] [Module k A]
variable (ρ : Representation k G A) {X : Type*} [MulAction G X]

/-- A function `φ : X → A` is invariant under `Representation.funLeft ρ X` exactly when it is
equivariant, `φ (g • x) = ρ g (φ x)`. -/
theorem mem_invariants_funLeft_iff {φ : X → A} :
    φ ∈ (ρ.funLeft X).invariants ↔ ∀ (g : G) (x : X), φ (g • x) = ρ g (φ x) := by
  simp only [mem_invariants, funext_iff, funLeft_apply]
  refine ⟨fun h g x ↦ ?_, fun h g x ↦ ?_⟩
  · simpa using (h g (g • x)).symm
  · rw [← h, smul_inv_smul]

/-- The value at `x` of an invariant function is fixed by the stabilizer of `x`. -/
theorem stabilizer_le_stabilizer_apply {φ : X → A} (hφ : φ ∈ (ρ.funLeft X).invariants) (x : X) :
    MulAction.stabilizer G x ≤ ρ.stabilizer (φ x) := fun g hg ↦ by
  rw [mem_stabilizer, ← (mem_invariants_funLeft_iff ρ).1 hφ, MulAction.mem_stabilizer_iff.1 hg]

/-- The values at `x` of the invariant functions `X → A` are exactly the vectors fixed by the
stabilizer of `x`. An invariant vector `w` is the value of the function sending `g • x` to
`ρ g w` and vanishing off the orbit of `x`. -/
theorem map_proj_invariants_funLeft (x : X) :
    (ρ.funLeft X).invariants.map (LinearMap.proj x) =
      invariants (ρ.comp (MulAction.stabilizer G x).subtype) := by
  classical
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact mem_invariants_comp_subtype_iff.2 (stabilizer_le_stabilizer_apply ρ hφ x)
  have hw' := mem_invariants_comp_subtype_iff.1 hw
  have hfac : (fun g : G ↦ ρ g w).FactorsThrough (· • x) := fun g h hgh ↦ by
    dsimp only at hgh ⊢
    have : g⁻¹ * h ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hgh, inv_smul_smul]
    conv_lhs => rw [← mem_stabilizer.1 (hw' this)]
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  let φ : X → A := extend (· • x) (fun g ↦ ρ g w) 0
  have hφ (g : G) : φ (g • x) = ρ g w := hfac.extend_apply 0 g
  refine ⟨φ, (mem_invariants_funLeft_iff ρ).2 fun h y ↦ ?_, by simpa using hφ 1⟩
  by_cases hy : ∃ g : G, g • x = y
  · obtain ⟨g, rfl⟩ := hy
    rw [smul_smul, hφ, hφ, map_mul, mul_apply_eq_comp]
  · have hy' : ¬∃ g : G, g • x = h • y := fun ⟨g, hg⟩ ↦
      hy ⟨h⁻¹ * g, by rw [mul_smul, hg, inv_smul_smul]⟩
    simp only [φ, extend_apply' _ _ _ hy, extend_apply' _ _ _ hy', Pi.zero_apply, map_zero]

/-- **The cutoff average is a projection onto the invariants.** Its values are invariant
functions, and it fixes every invariant function. -/
theorem isProj_cutoffAverage {c : X → k} (hc : ∀ x, ∑ᶠ g : G, c (g • x) = 1) :
    LinearMap.IsProj (ρ.funLeft X).invariants (ρ.cutoffAverage hc) where
  map_mem φ := by
    rw [mem_invariants_funLeft_iff]
    intro h x
    have hfin : HasFiniteSupport _ := hasFiniteSupport_of_finsum_eq_one (hc x)
    -- Reindex the sum at `h • x` by `g ↦ g * h⁻¹`.
    rw [cutoffAverage_apply, cutoffAverage_apply, map_finsum _ (hfin.fun_smul_left _),
      ← finsum_comp_equiv (Equiv.mulRight h⁻¹)]
    simp [mul_smul]
  map_id φ hφ := by
    rw [mem_invariants_funLeft_iff] at hφ
    ext x
    simp only [cutoffAverage_apply, hφ, inv_self_apply]
    rw [← finsum_smul' (hasFiniteSupport_of_finsum_eq_one (hc x)), hc, one_smul]

end Ring

section Weight

variable {k G A : Type*} [Semiring k] [Group G] [Fintype G] [AddCommGroup A] [Module k A]
variable (ρ : Representation k G A) {X : Type*} [MulAction G X]

/-- **Conjugates of multiplication by a weight.** If `u : X → ℤ` satisfies
`∑_g u (g • x) = c` for every `x`, the operator `Ψ` multiplying a function `X → A` pointwise by
`u` satisfies `∑_g g⁻¹ Ψ g = c` for the representation `Representation.funLeft ρ X`. -/
theorem sum_funLeft_inv_comp_piMap_comp_funLeft {u : X → ℤ} {c : ℤ}
    (hu : ∀ x, ∑ g : G, u (g • x) = c) :
    ∑ g : G, ρ.funLeft X g⁻¹ ∘ₗ LinearMap.piMap (fun x ↦ u x • (LinearMap.id : A →ₗ[k] A)) ∘ₗ
      ρ.funLeft X g = c • LinearMap.id := by
  ext φ x
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, funLeft_apply,
    LinearMap.coe_piMap, Pi.map_apply, inv_inv, inv_smul_smul, LinearMap.smul_apply,
    LinearMap.id_apply, map_zsmul, inv_self_apply, ← Finset.sum_smul, hu, Pi.smul_apply]

end Weight

end Representation
