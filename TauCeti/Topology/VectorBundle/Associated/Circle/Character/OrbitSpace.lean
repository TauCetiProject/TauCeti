/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Rational
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.FiberBundle.Principal.OrbitExtension
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
import TauCeti.Topology.Algebra.GroupAction.CharacterAverage

/-!
# First Chern classes of characters on orbit spaces of actions that need not be free

Let a group `G` act on a space `M` and let `χ : G → U(1)` be a character. When `G` acts freely and
`M → M / G` is a principal bundle, `χ` defines the line bundle `M ×_χ ℂ` over `M / G`, with first
Chern class in `H²(M / G; ℤ)`. When the action has nontrivial finite stabilizers, as on a level of
regular values of a moment map, `M → M / G` is a principal bundle only in the sense of orbifolds,
and `M ×_χ ℂ` is an orbifold line bundle: its fibre over the orbit of `x` is the quotient of `ℂ` by
`χ(G_x)`. It still has a first Chern class, but in the *rational* cohomology of the orbit space.
This file constructs that class.

**The integral class.** If `χ` is locally trivialized by equivariant maps to `U(1)`
(`TauCeti.HasLocalEquivariantMaps`), then `M ×_χ U(1) → M / G` is a principal `U(1)`-bundle although
`G` need not act freely, and

`TauCeti.orbitFirstChernClass h ∈ H²(M / G; ℤ)`

is its first Chern class. For a continuous character of a compact group acting continuously on a
normal Hausdorff space the condition says that `χ` is trivial on all stabilizers
(`TauCeti.hasLocalEquivariantMaps_iff_stabilizer_le_ker`).

**The rational class.** If the stabilizers are finite of bounded exponent, then a power `χᵏ` with
`k ≠ 0` is trivial on all of them, although `χ` is not. The orbifold line bundle `M ×_χ ℂ` has the
honest line bundle `M ×_{χᵏ} ℂ` as its `k`-th tensor power, so its first Chern class is

`TauCeti.orbitRationalFirstChernClass M χ = c₁(M ×_{χᵏ} ℂ) / k ∈ H²(M / G; ℚ)`.

It is the class determined by `k • c₁(M; χ) = c₁(M; χᵏ)` for one, equivalently for every, such `k`
(`TauCeti.eq_orbitRationalFirstChernClass_iff`). It is additive in `χ`
(`TauCeti.orbitRationalFirstChernClass_mul`), it is the image of the integral class when that is
defined (`TauCeti.orbitRationalFirstChernClass_eq_singularCohomologyIntegralToRational`), and `k`
times its values on `H₂(M / G; ℤ)` are integers
(`TauCeti.nsmul_singularKronecker_orbitRationalFirstChernClass`).

Both classes are natural for equivariant maps
(`TauCeti.singularCohomologyMap_orbitRelQuotientMap_orbitRationalFirstChernClass`).

**Comparison with principal bundles.** Let `P → B` be an honest principal `G`-bundle and
`φ : P → M` a continuous map with `φ (p · g) = g⁻¹ • φ p`, covering `f : B → M / G`. Then

`f^* c₁(M; χ) = c₁(P ×_χ ℂ)`

in `H²(B; ℤ)` for the integral class
(`TauCeti.PrincipalBundle.singularCohomologyMap_orbitFirstChernClass`) and in `H²(B; ℚ)` for the
rational one (`TauCeti.PrincipalBundle.singularCohomologyMap_orbitRationalFirstChernClass`). The
main case is the Borel construction: for a free action on `N`, the projection `N × M → M` covers
`(N × M) / G → M / G`, so the rational class of the orbit space pulls back to the class of the
honest principal bundle `N × M → (N × M) / G`.

## Main definitions

* `TauCeti.orbitFirstChernClass h`: the integral first Chern class of a character with local
  equivariant maps.
* `TauCeti.orbitRationalFirstChernClass M χ`: the rational first Chern class of a character some
  nonzero power of which has local equivariant maps; it is zero by convention otherwise.

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapters 1 and 2.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2.
* A. M. Gleason, *Spaces with a compact Lie group of transformations*, Proc. Amer. Math. Soc. 1
  (1950), 35–43 (equivariant functions obtained by averaging).
-/

public section

noncomputable section

open Bundle CategoryTheory Function MulAction MulOpposite Set Topology

namespace TauCeti

/-! ### Characters with local equivariant maps -/

section Compact

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace M] [NormalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]
  {χ : G →* Circle}

/-- **A character of a compact group is locally trivialized exactly when it kills the
stabilizers.** For a compact group acting on a normal Hausdorff space, a continuous character `χ`
has local equivariant maps to `U(1)` if and only if it is trivial on every stabilizer. -/
theorem hasLocalEquivariantMaps_iff_stabilizer_le_ker (hχ : Continuous χ) :
    HasLocalEquivariantMaps M χ ↔ ∀ x : M, stabilizer G x ≤ χ.ker := by
  refine ⟨fun h ↦ h.stabilizer_le_ker, fun h ↦ .of_forall_exists fun x ↦ ?_⟩
  -- A function of weight `χ` which does not vanish at `x`, and its phase.
  obtain ⟨F, hF, hFχ, hFx⟩ := (exists_continuous_smul_eq_mul_ne_zero_iff hχ).2 (h x)
  obtain ⟨u, hu, -, huχ⟩ := exists_continuousOn_phase_smul_eq_mul hF hFχ
  exact ⟨{y | F y ≠ 0}, isOpen_ne_fun hF continuous_const, hFx,
    fun g y hy ↦ by simpa [hFχ] using hy, u, hu, huχ⟩

/-- **Powers of characters descend past stabilizers of bounded exponent.** If a compact group acts
on a normal Hausdorff space and `sᵏ = 1` for every element `s` of every stabilizer, then the `k`-th
power of every continuous character has local equivariant maps to `U(1)`. -/
theorem HasLocalEquivariantMaps.pow_of_forall_stabilizer_pow_eq_one (hχ : Continuous χ) {k : ℕ}
    (hk : ∀ x : M, ∀ s ∈ stabilizer G x, s ^ k = 1) : HasLocalEquivariantMaps M (χ ^ k) :=
  (hasLocalEquivariantMaps_iff_stabilizer_le_ker (hχ.pow k)).2 fun x s hs ↦ by
    rw [MonoidHom.mem_ker, pow_apply, ← map_pow, hk x s hs, map_one]

end Compact

/-! ### The integral class -/

section Integral

variable {G : Type*} [Group G] {M : Type} [TopologicalSpace M] [MulAction G M]
  [ContinuousConstSMul G M]

/-- **The first Chern class of a character on an orbit space.** Let `G` act on `M`, not necessarily
freely, and let the character `χ : G → U(1)` have local equivariant maps. This is the first Chern
class in `H²(M / G; ℤ)` of the principal `U(1)`-bundle `M ×_χ U(1) → M / G`, that is of the line
bundle whose total space is the quotient of `M × ℂ` by `(x, w) ∼ (g • x, χ(g) w)`. -/
def orbitFirstChernClass {χ : G →* Circle} (h : HasLocalEquivariantMaps M χ) :
    (TopCat.of (orbitRel.Quotient G M)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  letI := OrbitExtension.fiberBundle h
  haveI := OrbitExtension.principalBundle h
  PrincipalBundle.characterFirstChernClass (OrbitExtension.Fiber χ M)
    (ContinuousMonoidHom.id Circle)

/-- The first Chern class of a character on an orbit space is that of the identity character of the
principal bundle `M ×_χ U(1) → M / G`. -/
theorem orbitFirstChernClass_def {χ : G →* Circle} (h : HasLocalEquivariantMaps M χ) :
    letI := OrbitExtension.fiberBundle h
    haveI := OrbitExtension.principalBundle h
    orbitFirstChernClass h = PrincipalBundle.characterFirstChernClass (OrbitExtension.Fiber χ M)
      (ContinuousMonoidHom.id Circle) :=
  (rfl)

/-- The first Chern class of a character on an orbit space depends only on the character. -/
theorem orbitFirstChernClass_congr {χ ψ : G →* Circle} (h : HasLocalEquivariantMaps M χ)
    (hχψ : χ = ψ) : orbitFirstChernClass h = orbitFirstChernClass (hχψ ▸ h) := by
  subst hχψ
  rfl

/-- **Characters of `M ×_ρ T` along equivariant maps from a principal bundle.** Let `P → B` be a
principal `K`-bundle and `Φ : P → M ×_ρ T` a continuous map covering `f : B → M / G`, with
`Φ (p · k) = Φ p · θ k`. If characters `χ` of `K` and `ψ` of `T` satisfy `ψ (θ k) = χ k`, then the
first Chern class of `ψ` pulls back along `f` to that of `χ`. -/
theorem OrbitExtension.singularCohomologyMap_characterFirstChernClass {T : Type} [Group T]
    [TopologicalSpace T] [IsTopologicalGroup T] {ρ : G →* T} (h : HasLocalEquivariantMaps M ρ)
    {K B : Type} [Group K] [TopologicalSpace K] [TopologicalSpace B] (P : B → Type)
    [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)] [FiberBundle K P]
    [∀ b, MulAction Kᵐᵒᵖ (P b)] [PrincipalBundle K P] {χ : K →ₜ* Circle} {ψ : T →ₜ* Circle}
    {f : C(B, orbitRel.Quotient G M)} {Φ : TotalSpace K P → OrbitExtension ρ M} {θ : K → T}
    (hΦ : Continuous Φ) (hΦf : ∀ p, OrbitExtension.proj ρ M (Φ p) = f p.proj)
    (hΦθ : ∀ b (p : P b) (k : K), Φ ⟨b, op k • p⟩ = op (θ k) • Φ ⟨b, p⟩)
    (hθ : ∀ k, ψ (θ k) = χ k) :
    letI := OrbitExtension.fiberBundle h
    haveI := OrbitExtension.principalBundle h
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2
        (PrincipalBundle.characterFirstChernClass (OrbitExtension.Fiber ρ M) ψ) =
      PrincipalBundle.characterFirstChernClass P χ := by
  let _ := OrbitExtension.fiberBundle h
  have := OrbitExtension.principalBundle h
  exact PrincipalBundle.singularCohomologyMap_characterFirstChernClass_of_equivariant P
    (OrbitExtension.Fiber ρ M) (φ := fun b p ↦ ⟨Φ ⟨b, p⟩, hΦf ⟨b, p⟩⟩)
    (fun b p k ↦ Subtype.ext ((hΦθ b p k).trans
      (MapFiber.coe_smul OrbitExtension.proj_smul (op (θ k)) (b := f b)
        ⟨Φ ⟨b, p⟩, hΦf ⟨b, p⟩⟩).symm)) hθ
    ((MapFiber.totalSpaceHomeomorph T (OrbitExtension.proj ρ M)).comp_continuous_iff.1
      (hΦ.congr fun p ↦ (MapFiber.totalSpaceHomeomorph_apply
        ⟨f p.proj, ⟨Φ p, hΦf p⟩⟩).symm))

/-- **Naturality of the characters of `M ×_ρ T`.** Let `φ : M → M'` be equivariant along
`σ : G → G'` and `τ : T → T'` a homomorphism with `τ ∘ ρ = ρ' ∘ σ`, both continuous. If characters
`ψ` of `T` and `ψ'` of `T'` satisfy `ψ' ∘ τ = ψ`, then the first Chern class of `ψ'` on
`M' ×_ρ' T' → M' / G'` pulls back along `M / G → M' / G'` to that of `ψ` on `M ×_ρ T → M / G`. -/
theorem OrbitExtension.singularCohomologyMap_orbitRelQuotientMap_characterFirstChernClass
    {G' : Type*} [Group G'] {M' : Type} [TopologicalSpace M'] [MulAction G' M']
    [ContinuousConstSMul G' M'] {T T' : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [Group T'] [TopologicalSpace T'] [IsTopologicalGroup T'] {ρ : G →* T} {ρ' : G' →* T'}
    {σ : G → G'} (h : HasLocalEquivariantMaps M ρ) (h' : HasLocalEquivariantMaps M' ρ')
    (φ : M →ₑ[σ] M') (hφ : Continuous φ) {τ : T →* T'} (hτ : Continuous τ)
    (hτρ : ∀ g, τ (ρ g) = ρ' (σ g)) {ψ : T →ₜ* Circle} {ψ' : T' →ₜ* Circle}
    (hψ : ∀ t, ψ' (τ t) = ψ t) :
    letI := OrbitExtension.fiberBundle h
    haveI := OrbitExtension.principalBundle h
    letI := OrbitExtension.fiberBundle h'
    haveI := OrbitExtension.principalBundle h'
    TopCat.singularCohomologyMap (TopCat.ofHom
        ⟨φ.orbitRelQuotientMap, φ.continuous_orbitRelQuotientMap hφ⟩) 2
        (PrincipalBundle.characterFirstChernClass (OrbitExtension.Fiber ρ' M') ψ') =
      PrincipalBundle.characterFirstChernClass (OrbitExtension.Fiber ρ M) ψ := by
  let _ := OrbitExtension.fiberBundle h
  have := OrbitExtension.principalBundle h
  exact OrbitExtension.singularCohomologyMap_characterFirstChernClass h' (OrbitExtension.Fiber ρ M)
    (θ := τ) (Φ := fun p ↦ OrbitExtension.map φ τ hτρ p.snd.val)
    ((OrbitExtension.continuous_map _ _ _ hφ hτ).comp
      ((MapFiber.totalSpaceHomeomorph T (OrbitExtension.proj ρ M)).continuous.congr
        MapFiber.totalSpaceHomeomorph_apply))
    (fun p ↦ (OrbitExtension.proj_map _ _ _ _).trans
      (congrArg φ.orbitRelQuotientMap p.snd.property))
    (fun _ p t ↦ (congrArg _ (MapFiber.coe_smul OrbitExtension.proj_smul _ _)).trans
      (OrbitExtension.map_op_smul _ _ _ t p.val)) hψ

/-- **The characters of the principal bundle `M ×_ρ T → M / G`.** Let `ρ : G → T` have local
equivariant maps. The first Chern class of the character `χ` of the principal `T`-bundle
`M ×_ρ T → M / G` is that of the character `χ ∘ ρ` of `G` on the orbit space. -/
theorem OrbitExtension.characterFirstChernClass_eq {T : Type} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] {ρ : G →* T} (h : HasLocalEquivariantMaps M ρ) (χ : T →ₜ* Circle) :
    letI := OrbitExtension.fiberBundle h
    haveI := OrbitExtension.principalBundle h
    PrincipalBundle.characterFirstChernClass (OrbitExtension.Fiber ρ M) χ =
      orbitFirstChernClass (h.comp (χ := (χ : T →* Circle)) (map_continuous χ)) := by
  have H := OrbitExtension.singularCohomologyMap_orbitRelQuotientMap_characterFirstChernClass h
    (h.comp (χ := (χ : T →* Circle)) (map_continuous χ)) (MulActionHom.id G) continuous_id
    (map_continuous χ) (fun _ ↦ rfl) (ψ := χ) (ψ' := ContinuousMonoidHom.id Circle) fun _ ↦ rfl
  have hid : (⟨(MulActionHom.id G (X := M)).orbitRelQuotientMap,
      (MulActionHom.id G).continuous_orbitRelQuotientMap continuous_id⟩ :
        C(orbitRel.Quotient G M, orbitRel.Quotient G M)) = ContinuousMap.id _ :=
    ContinuousMap.ext fun q ↦ by simp
  rw [← H, ← orbitFirstChernClass_def, hid, TopCat.ofHom_id, TopCat.singularCohomologyMap_id,
    ModuleCat.id_apply]

/-- **Naturality of the first Chern class of a character on an orbit space.** Let `φ : M → M'` be
continuous and equivariant along `σ : G → G'`, and let the characters `χ` of `G` and `χ'` of `G'`
satisfy `χ' (σ g) = χ g`. Then the first Chern class of `χ'` pulls back along `M / G → M' / G'` to
that of `χ`. -/
theorem singularCohomologyMap_orbitRelQuotientMap_orbitFirstChernClass {G' : Type*} [Group G']
    {M' : Type} [TopologicalSpace M'] [MulAction G' M'] [ContinuousConstSMul G' M'] {σ : G → G'}
    {χ : G →* Circle} {χ' : G' →* Circle} (h : HasLocalEquivariantMaps M χ)
    (h' : HasLocalEquivariantMaps M' χ') (φ : M →ₑ[σ] M') (hφ : Continuous φ)
    (hσ : ∀ g, χ' (σ g) = χ g) :
    TopCat.singularCohomologyMap (TopCat.ofHom
        ⟨φ.orbitRelQuotientMap, φ.continuous_orbitRelQuotientMap hφ⟩) 2 (orbitFirstChernClass h') =
      orbitFirstChernClass h := by
  rw [orbitFirstChernClass_def h', orbitFirstChernClass_def h]
  exact OrbitExtension.singularCohomologyMap_orbitRelQuotientMap_characterFirstChernClass h h' φ hφ
    (τ := MonoidHom.id Circle) continuous_id (fun g ↦ (hσ g).symm) fun _ ↦ rfl

section Characters

variable {χ ψ : G →* Circle}

/-- **The first Chern class of a character on an orbit space is additive in the character.** -/
theorem orbitFirstChernClass_mul (h : HasLocalEquivariantMaps M χ)
    (h' : HasLocalEquivariantMaps M ψ) :
    orbitFirstChernClass (h.mul h') = orbitFirstChernClass h + orbitFirstChernClass h' := by
  -- Read all three classes on the principal `U(1) × U(1)`-bundle of `(χ, ψ)`.
  let _ := OrbitExtension.fiberBundle (h.prod h')
  have := OrbitExtension.principalBundle (h.prod h')
  have H := PrincipalBundle.characterFirstChernClass_mul (OrbitExtension.Fiber (χ.prod ψ) M)
    (ContinuousMonoidHom.fst Circle Circle) (ContinuousMonoidHom.snd Circle Circle)
  rwa [OrbitExtension.characterFirstChernClass_eq (h.prod h'),
    OrbitExtension.characterFirstChernClass_eq (h.prod h'),
    OrbitExtension.characterFirstChernClass_eq (h.prod h')] at H

/-- The `k`-th power of a character has `k` times its first Chern class on the orbit space. -/
theorem orbitFirstChernClass_pow (h : HasLocalEquivariantMaps M χ) (k : ℕ) :
    orbitFirstChernClass (h.pow k) = k • orbitFirstChernClass h := by
  let _ := OrbitExtension.fiberBundle h
  have := OrbitExtension.principalBundle h
  have H := PrincipalBundle.characterFirstChernClass_pow (OrbitExtension.Fiber χ M)
    (ContinuousMonoidHom.id Circle) k
  rw [OrbitExtension.characterFirstChernClass_eq h, ← orbitFirstChernClass_def] at H
  exact (orbitFirstChernClass_congr _ (MonoidHom.ext fun _ ↦ by simp)).trans H

/-- The trivial character has first Chern class zero on the orbit space. -/
@[simp]
theorem orbitFirstChernClass_one (h : HasLocalEquivariantMaps M (1 : G →* Circle)) :
    orbitFirstChernClass h = 0 := by
  have H := orbitFirstChernClass_pow h 0
  rwa [zero_smul, orbitFirstChernClass_congr _ (pow_zero _)] at H

/-- The inverse of a character has the negative of its first Chern class on the orbit space. -/
theorem orbitFirstChernClass_inv (h : HasLocalEquivariantMaps M χ) :
    orbitFirstChernClass h.inv = -orbitFirstChernClass h := by
  rw [eq_neg_iff_add_eq_zero, ← orbitFirstChernClass_mul,
    orbitFirstChernClass_congr _ (inv_mul_cancel χ), orbitFirstChernClass_one]

end Characters

end Integral

/-- **The first Chern class of a character on an orbit space pulls back to principal bundles.**
Let `P → B` be a principal `G`-bundle and `φ : P → M` a continuous map with
`φ (p · g) = g⁻¹ • φ p`, covering `f : B → M / G`. If the character `χ` of `G` has local equivariant
maps on `M`, then `f^* c₁(M; χ) = c₁(P ×_χ ℂ)` in `H²(B; ℤ)`. -/
theorem PrincipalBundle.singularCohomologyMap_orbitFirstChernClass {G M B : Type} [Group G]
    [TopologicalSpace G] [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]
    [TopologicalSpace B] (P : B → Type) [TopologicalSpace (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [PrincipalBundle G P] {χ : G →ₜ* Circle}
    (h : HasLocalEquivariantMaps M (χ : G →* Circle)) {f : C(B, orbitRel.Quotient G M)}
    {φ : TotalSpace G P → M} (hφ : Continuous φ)
    (hφG : ∀ b (p : P b) (g : G), φ ⟨b, op g • p⟩ = g⁻¹ • φ ⟨b, p⟩)
    (hφf : ∀ p, Quotient.mk (orbitRel G M) (φ p) = f p.proj) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (orbitFirstChernClass h) =
      characterFirstChernClass P χ := by
  rw [orbitFirstChernClass_def]
  refine OrbitExtension.singularCohomologyMap_characterFirstChernClass h P (θ := χ)
    (Φ := fun p ↦ OrbitExtension.mk (χ : G →* Circle) (φ p) 1)
    (OrbitExtension.continuous_mk.comp (hφ.prodMk continuous_const)) (fun p ↦ by simp [hφf])
    (fun b p g ↦ ?_) fun _ ↦ rfl
  rw [hφG, OrbitExtension.mk_smul_left, OrbitExtension.op_smul_mk]
  simp

/-! ### The rational class -/

section Rational

variable {G : Type*} [Group G] {M : Type} [TopologicalSpace M] [MulAction G M]
  [ContinuousConstSMul G M]

open Classical in
variable (M) in
/-- **The rational first Chern class of a character on an orbit space.** Let `G` act on `M`, and
let `χ : G → U(1)` be a character some power `χᵏ` of which, with `k ≠ 0`, has local equivariant
maps; this is automatic for a continuous character of a compact group acting continuously on a
normal Hausdorff space with finite stabilizers, finitely many up to conjugacy. This is the class
`c₁(M ×_{χᵏ} ℂ) / k ∈ H²(M / G; ℚ)`, the rational first Chern class of the orbifold line bundle
`M ×_χ ℂ` over `M / G`. It does not depend on `k` (`TauCeti.eq_orbitRationalFirstChernClass_iff`).
By convention it is `0` when no nonzero power of `χ` has local equivariant maps
(`TauCeti.orbitRationalFirstChernClass_of_not_exists`). -/
def orbitRationalFirstChernClass (χ : G →* Circle) :
    (TopCat.of (orbitRel.Quotient G M)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ ℚ) 2 :=
  if h : ∃ k : ℕ, k ≠ 0 ∧ HasLocalEquivariantMaps M (χ ^ k) then
    ((TopCat.bijective_nsmul_singularCohomology_rat h.choose_spec.1).2
      (TopCat.singularCohomologyIntegralToRational _ 2
        (orbitFirstChernClass h.choose_spec.2))).choose
  else 0

variable {χ ψ : G →* Circle} {k : ℕ}

/-- The rational first Chern class is zero, by convention, for a character no nonzero power of which
has local equivariant maps. -/
theorem orbitRationalFirstChernClass_of_not_exists
    (h : ¬∃ k : ℕ, k ≠ 0 ∧ HasLocalEquivariantMaps M (χ ^ k)) :
    orbitRationalFirstChernClass M χ = 0 := by
  rw [orbitRationalFirstChernClass, dite_eq_right h]

/-- **The rational first Chern class and the powers of a character.** If `χᵏ` has local equivariant
maps, then `k` times the rational first Chern class of `χ` is the image in rational cohomology of
the integral first Chern class of `χᵏ`. -/
theorem nsmul_orbitRationalFirstChernClass (h : HasLocalEquivariantMaps M (χ ^ k)) :
    k • orbitRationalFirstChernClass M χ =
      TopCat.singularCohomologyIntegralToRational _ 2 (orbitFirstChernClass h) := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [zero_smul, orbitFirstChernClass_congr h (pow_zero χ), orbitFirstChernClass_one, map_zero]
  have H : ∃ k : ℕ, k ≠ 0 ∧ HasLocalEquivariantMaps M (χ ^ k) := ⟨k, hk, h⟩
  -- Let `m` be the exponent chosen in the definition, and compare `m k` times both sides.
  obtain ⟨hm, h'⟩ := H.choose_spec
  have hspec : H.choose • orbitRationalFirstChernClass M χ =
      TopCat.singularCohomologyIntegralToRational _ 2 (orbitFirstChernClass h') := by
    rw [orbitRationalFirstChernClass, dite_eq_left H]
    exact ((TopCat.bijective_nsmul_singularCohomology_rat hm).2 _).choose_spec
  refine (TopCat.bijective_nsmul_singularCohomology_rat hm).1 ?_
  dsimp only
  rw [smul_comm, hspec, ← map_nsmul, ← map_nsmul, ← orbitFirstChernClass_pow,
    ← orbitFirstChernClass_pow]
  exact congrArg _ (orbitFirstChernClass_congr _ (pow_right_comm χ _ _))

/-- **Characterization of the rational first Chern class.** If `χᵏ` has local equivariant maps, for
some `k ≠ 0`, then the rational first Chern class of `χ` is the only class `c` for which `k • c` is
the image of the integral first Chern class of `χᵏ`. -/
theorem eq_orbitRationalFirstChernClass_iff (hk : k ≠ 0) (h : HasLocalEquivariantMaps M (χ ^ k))
    {c : (TopCat.of (orbitRel.Quotient G M)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ ℚ) 2} :
    c = orbitRationalFirstChernClass M χ ↔
      k • c = TopCat.singularCohomologyIntegralToRational _ 2 (orbitFirstChernClass h) := by
  rw [← nsmul_orbitRationalFirstChernClass h]
  exact (TopCat.bijective_nsmul_singularCohomology_rat hk).1.eq_iff.symm

/-- **The rational class extends the integral one.** If `χ` itself has local equivariant maps, its
rational first Chern class is the image of its integral first Chern class. -/
theorem orbitRationalFirstChernClass_eq_singularCohomologyIntegralToRational
    (h : HasLocalEquivariantMaps M χ) :
    orbitRationalFirstChernClass M χ =
      TopCat.singularCohomologyIntegralToRational _ 2 (orbitFirstChernClass h) := by
  rw [eq_comm, eq_orbitRationalFirstChernClass_iff one_ne_zero (h.pow 1), one_smul]
  exact congrArg _ (orbitFirstChernClass_congr h (pow_one χ).symm)

/-- **The rational first Chern class is additive in the character**, for characters with nonzero
powers that have local equivariant maps. -/
theorem orbitRationalFirstChernClass_mul {l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0)
    (h : HasLocalEquivariantMaps M (χ ^ k)) (h' : HasLocalEquivariantMaps M (ψ ^ l)) :
    orbitRationalFirstChernClass M (χ * ψ) =
      orbitRationalFirstChernClass M χ + orbitRationalFirstChernClass M ψ := by
  have h₁ : HasLocalEquivariantMaps M (χ ^ (k * l)) := pow_mul χ k l ▸ h.pow l
  have h₂ : HasLocalEquivariantMaps M (ψ ^ (k * l)) := pow_mul' ψ k l ▸ h'.pow k
  have h₃ : HasLocalEquivariantMaps M ((χ * ψ) ^ (k * l)) := mul_pow χ ψ (k * l) ▸ h₁.mul h₂
  rw [eq_comm, eq_orbitRationalFirstChernClass_iff (mul_ne_zero hk hl) h₃, smul_add,
    nsmul_orbitRationalFirstChernClass h₁, nsmul_orbitRationalFirstChernClass h₂, ← map_add,
    ← orbitFirstChernClass_mul]
  exact congrArg _ (orbitFirstChernClass_congr _ (mul_pow χ ψ (k * l)).symm)

/-- The trivial character has rational first Chern class zero. -/
@[simp]
theorem orbitRationalFirstChernClass_one :
    orbitRationalFirstChernClass M (1 : G →* Circle) = 0 := by
  rw [orbitRationalFirstChernClass_eq_singularCohomologyIntegralToRational .one,
    orbitFirstChernClass_one, map_zero]

/-- The `n`-th power of a character has `n` times its rational first Chern class. -/
@[simp]
theorem orbitRationalFirstChernClass_pow (χ : G →* Circle) (n : ℕ) :
    orbitRationalFirstChernClass M (χ ^ n) = n • orbitRationalFirstChernClass M χ := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [pow_zero, orbitRationalFirstChernClass_one, zero_smul]
  by_cases H : ∃ k : ℕ, k ≠ 0 ∧ HasLocalEquivariantMaps M (χ ^ k)
  · obtain ⟨k, hk, h⟩ := H
    have h' : HasLocalEquivariantMaps M ((χ ^ n) ^ k) := pow_right_comm χ k n ▸ h.pow n
    rw [eq_comm, eq_orbitRationalFirstChernClass_iff hk h', smul_comm,
      nsmul_orbitRationalFirstChernClass h, ← map_nsmul, ← orbitFirstChernClass_pow]
    exact congrArg _ (orbitFirstChernClass_congr _ (pow_right_comm χ k n))
  · rw [orbitRationalFirstChernClass_of_not_exists H, smul_zero,
      orbitRationalFirstChernClass_of_not_exists]
    rintro ⟨k, hk, h⟩
    exact H ⟨n * k, mul_ne_zero hn hk, pow_mul χ n k ▸ h⟩

/-- The inverse of a character has the negative of its rational first Chern class. -/
@[simp]
theorem orbitRationalFirstChernClass_inv (χ : G →* Circle) :
    orbitRationalFirstChernClass M χ⁻¹ = -orbitRationalFirstChernClass M χ := by
  by_cases H : ∃ k : ℕ, k ≠ 0 ∧ HasLocalEquivariantMaps M (χ ^ k)
  swap
  · rw [orbitRationalFirstChernClass_of_not_exists H, neg_zero,
      orbitRationalFirstChernClass_of_not_exists]
    rintro ⟨k, hk, h⟩
    exact H ⟨k, hk, by simpa using h.inv⟩
  obtain ⟨k, hk, h⟩ := H
  have h' : HasLocalEquivariantMaps M (χ⁻¹ ^ k) := inv_pow χ k ▸ h.inv
  rw [eq_neg_iff_add_eq_zero, ← orbitRationalFirstChernClass_mul hk hk h' h, inv_mul_cancel,
    orbitRationalFirstChernClass_one]

/-- An integer power `χⁿ` of a character has `n` times its rational first Chern class. -/
@[simp]
theorem orbitRationalFirstChernClass_zpow (χ : G →* Circle) (n : ℤ) :
    orbitRationalFirstChernClass M (χ ^ n) = n • orbitRationalFirstChernClass M χ := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, orbitRationalFirstChernClass_inv,
      orbitRationalFirstChernClass_pow, negSucc_zsmul]

/-- **Naturality of the rational first Chern class of a character on an orbit space.** Let
`φ : M → M'` be continuous and equivariant along `σ : G → G'`, and let the characters `χ` of `G` and
`χ'` of `G'` satisfy `χ' (σ g) = χ g`. If a nonzero power of `χ'` has local equivariant maps on
`M'`, then the rational first Chern class of `χ'` pulls back along `M / G → M' / G'` to that of
`χ`. -/
theorem singularCohomologyMap_orbitRelQuotientMap_orbitRationalFirstChernClass {G' : Type*}
    [Group G'] {M' : Type} [TopologicalSpace M'] [MulAction G' M'] [ContinuousConstSMul G' M']
    {σ : G → G'} {χ' : G' →* Circle} (hk : k ≠ 0)
    (h' : HasLocalEquivariantMaps M' (χ' ^ k)) (φ : M →ₑ[σ] M') (hφ : Continuous φ)
    (hσ : ∀ g, χ' (σ g) = χ g) :
    TopCat.singularCohomologyMap (TopCat.ofHom
        ⟨φ.orbitRelQuotientMap, φ.continuous_orbitRelQuotientMap hφ⟩) 2
        (orbitRationalFirstChernClass M' χ') = orbitRationalFirstChernClass M χ := by
  have h : HasLocalEquivariantMaps M (χ ^ k) := h'.comap φ hφ fun g ↦ by simp [hσ g]
  rw [eq_orbitRationalFirstChernClass_iff hk h, ← map_nsmul, nsmul_orbitRationalFirstChernClass h',
    ← TopCat.singularCohomologyIntegralToRational_singularCohomologyMap,
    singularCohomologyMap_orbitRelQuotientMap_orbitFirstChernClass h h' φ hφ
      fun g ↦ by simp [hσ g]]

/-- **The values of the rational first Chern class.** If `χᵏ` has local equivariant maps, then `k`
times the value of the rational first Chern class of `χ` on a class `z ∈ H₂(M / G; ℤ)` is the
integer `⟨c₁(M; χᵏ), z⟩`. -/
theorem nsmul_singularKronecker_orbitRationalFirstChernClass
    (h : HasLocalEquivariantMaps M (χ ^ k))
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (orbitRel.Quotient G M))) :
    k • (((TopCat.of (orbitRel.Quotient G M)).singularKronecker ℤ 2
        (orbitRationalFirstChernClass M χ)).hom z : ℚ) =
      (((TopCat.of (orbitRel.Quotient G M)).singularKronecker ℤ 2
        (orbitFirstChernClass h)).hom z).down := by
  rw [← TopCat.singularKronecker_singularCohomologyIntegralToRational,
    ← nsmul_orbitRationalFirstChernClass h, map_nsmul, ModuleCat.hom_nsmul, LinearMap.smul_apply]

end Rational

/-- **The rational first Chern class of a character on an orbit space pulls back to principal
bundles.** Let `P → B` be a principal `G`-bundle and `φ : P → M` a continuous map with
`φ (p · g) = g⁻¹ • φ p`, covering `f : B → M / G`. If `χᵏ` has local equivariant maps on `M`, for
some `k ≠ 0`, then `f^* c₁(M; χ)` is the image of `c₁(P ×_χ ℂ)` in `H²(B; ℚ)`. The orbit
space `M / G` need not carry an honest line bundle of the character `χ`. -/
theorem PrincipalBundle.singularCohomologyMap_orbitRationalFirstChernClass {G M B : Type} [Group G]
    [TopologicalSpace G] [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]
    [TopologicalSpace B] (P : B → Type) [TopologicalSpace (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [PrincipalBundle G P] {χ : G →ₜ* Circle} {k : ℕ} (hk : k ≠ 0)
    (h : HasLocalEquivariantMaps M ((χ : G →* Circle) ^ k)) {f : C(B, orbitRel.Quotient G M)}
    {φ : TotalSpace G P → M} (hφ : Continuous φ)
    (hφG : ∀ b (p : P b) (g : G), φ ⟨b, op g • p⟩ = g⁻¹ • φ ⟨b, p⟩)
    (hφf : ∀ p, Quotient.mk (orbitRel G M) (φ p) = f p.proj) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (orbitRationalFirstChernClass M χ) =
      TopCat.singularCohomologyIntegralToRational _ 2 (characterFirstChernClass P χ) := by
  refine (TopCat.bijective_nsmul_singularCohomology_rat hk).1 ?_
  have hχk : (χ : G →* Circle) ^ k = ((χ ^ k : G →ₜ* Circle) : G →* Circle) :=
    MonoidHom.ext fun _ ↦ by simp
  have H := singularCohomologyMap_orbitFirstChernClass P (χ := χ ^ k) (hχk ▸ h) hφ hφG hφf
  dsimp only
  rw [← map_nsmul, nsmul_orbitRationalFirstChernClass h, orbitFirstChernClass_congr h hχk,
    ← TopCat.singularCohomologyIntegralToRational_singularCohomologyMap, ← map_nsmul,
    ← characterFirstChernClass_pow]
  exact congrArg _ H

end TauCeti
