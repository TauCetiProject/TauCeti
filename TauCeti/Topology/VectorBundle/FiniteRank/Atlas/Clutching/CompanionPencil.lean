/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Sphere
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.CompanionPencil

/-!
# Linearizing polynomial clutching functions

Let `X` be a paracompact regular space and `E` a complex bundle over `X`. Let `X × T` be glued from
two pieces `X × A` and `X × B` along `X × S¹`, as in `TauCeti.FiniteRankAtlas.prodClutchingFunctor`.
The main example is `T = S²`. Let `p` be a polynomial of degree at most `d`, with coefficients
endomorphisms of `E`, whose value `p(z)` is an automorphism of the pullback of `E` to `X × S¹`.

The companion pencil of `p` (`TauCeti.FiniteRankAtlas.companionPencilHom`) is an automorphism of the
pullback of `E^(d + 1)` that is linear in `z` and homotopic to `diag(1, …, 1, p(z))`. So the bundle
clutched by the pencil is the bundle clutched by `p(z)` plus `d` copies of the pullback of `E`
(`TauCeti.FiniteRankAtlas.nonempty_prodClutchingFunctor_obj_companionPencil_iso_biprod_pullback`).
In the same way, `zᵏ` times the pencil clutches the sum of the bundle clutched by `zᵏ p(z)` and `d`
copies of the bundle clutched from `E` by `zᵏ`
(`TauCeti.FiniteRankAtlas.nonempty_prodClutchingFunctor_obj_companionPencil_iso`).

The bundle clutched by the pencil is additive in the pair `(E, p)`
(`TauCeti.FiniteRankAtlas.nonempty_prodClutchingFunctor_obj_companionPencil_iso_biproduct`).

If `X` is compact, every clutching function is homotopic to some `z⁻ᵐ p(z)`. So every complex bundle
over `X × S²` becomes, after adding copies of the bundle clutched from some `E` by `z⁻ᵐ`, a bundle
clutched by `z⁻ᵐ` times a linear pencil
(`TauCeti.FiniteRankAtlas.exists_companionPencil_nonempty_sphereClutchingFunctor_obj_iso`). This is
the reduction to linear clutching functions in the elementary proof of Bott periodicity.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math.
  112 (1964), 229–247.
* A. Hatcher, *Vector Bundles and K-Theory*, §2.1.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Polynomial Topology
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u

variable {X : Type u} [TopologicalSpace X] [RegularSpace X]

section Product

variable [ParacompactSpace X] {A B T : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T] {m : C(Circle, A)} {g : C(Circle, B)} {i : C(A, T)} {j : C(B, T)}
  [CompactSpace A] [R1Space A] [RegularSpace B]
  {sq : IsPushout (TopCat.ofHom ((ContinuousMap.id X).prodMap m))
    (TopCat.ofHom ((ContinuousMap.id X).prodMap g)) (TopCat.ofHom ((ContinuousMap.id X).prodMap i))
    (TopCat.ofHom ((ContinuousMap.id X).prodMap j))} {hm : IsClosedEmbedding m}
  {E : FiniteRankAtlas ℂ X} {d : ℕ}

/-- **Linearization of a polynomial clutching function.** Let `p` be a polynomial of degree at most
`d` with `p(z)` invertible, and let `b` be a biproduct of `d + 1` copies of `E`. The bundle clutched
by `zᵏ` times the companion pencil of `p` is the sum of the bundle clutched by `zᵏ p(z)` and `d`
copies of the bundle clutched from `E` by `zᵏ`. -/
theorem nonempty_prodClutchingFunctor_obj_companionPencil_iso
    {b : Bicone fun _ : Fin (d + 1) ↦ E} (hb : b.IsBilimit) {p : (End E)[X]}
    (hp : p.natDegree ≤ d)
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback ContinuousMap.fst}
    (hφ : φ.hom = (polynomialEnd E p).asHom)
    {ψ : b.pt.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ b.pt.pullback ContinuousMap.fst}
    (hψ : ψ.hom = companionPencilHom hb p) (k : ℤ) :
    Nonempty ((prodClutchingFunctor ℂ sq hm).obj ⟨b.pt, b.pt, ψ ≪≫ circlePowIso _ k⟩ ≅
      (prodClutchingFunctor ℂ sq hm).obj ⟨E, E, φ ≪≫ circlePowIso _ k⟩ ⊞
        ⨁ fun _ : Fin d ↦ (prodClutchingFunctor ℂ sq hm).obj ⟨E, E, circlePowIso _ k⟩) := by
  obtain ⟨ψ', hψ', h⟩ := exists_companionPencilHom_finiteRankAtlasHomotopic hb hp hφ
  obtain rfl : ψ' = ψ := Iso.ext (hψ'.trans hψ.symm)
  let hP := pullbackBiconeIsBilimit (ContinuousMap.fst : C(X × Circle, X)) hb
  let σ : Fin (d + 1) → (E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback .fst) :=
    Fin.snoc (α := fun _ ↦ E.pullback .fst ≅ E.pullback .fst) (fun _ ↦ .refl _) φ
  let D (τ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback .fst) :=
    (prodClutchingFunctor ℂ sq hm).obj ⟨E, E, τ ≪≫ circlePowIso _ k⟩
  have hπ (i : Fin (d + 1)) : pullbackMap .fst (b.«π» i) ≫ (σ i ≪≫ circlePowIso _ k).hom =
      (hP.mapIso hP σ ≪≫ circlePowIso _ k).hom ≫ pullbackMap .fst (b.«π» i) := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← circlePowIso_hom_naturality,
      hP.mapIso_hom_π_assoc hP σ i, pullbackBicone_π]
  -- Replace the pencil by the homotopic automorphism `diag(1, …, 1, p(z))`, and split that.
  obtain ⟨e₁⟩ := nonempty_prodClutchingFunctor_obj_iso_of_finiteRankAtlasHomotopic (sq := sq)
    (hm := hm) (h.hcomp (.refl (circlePowIso _ k)))
  obtain ⟨e₂⟩ := nonempty_prodClutchingFunctor_obj_iso_biproduct (sq := sq) (hm := hm)
    (P := fun i ↦ ⟨E, E, σ i ≪≫ circlePowIso _ k⟩) hb hb (hP.mapIso hP σ ≪≫ circlePowIso _ k)
    hπ
  -- Separate the last summand from the others.
  let e₃ : (⨁ fun o ↦ D (σ (finSuccEquivLast.symm o))) ≅ ⨁ fun i ↦ D (σ i) :=
    biproduct.whiskerEquiv (f := fun o ↦ D (σ (finSuccEquivLast.symm o))) (g := fun i ↦ D (σ i))
      finSuccEquivLast.symm fun _ ↦ .refl _
  have hσ (j : Fin d) : σ (finSuccEquivLast.symm (.some j)) ≪≫ circlePowIso _ k =
      circlePowIso (E.pullback .fst) k := by simp [σ]
  exact ⟨e₁.symm ≪≫ e₂ ≪≫ e₃.symm ≪≫ biproductOptionIso _ ≪≫
    biprod.mapIso (eqToIso (by simp [D, σ]))
      (biproduct.mapIso fun j ↦ eqToIso (congrArg (fun τ ↦ (prodClutchingFunctor ℂ sq hm).obj
        ⟨E, E, τ⟩) (hσ j)))⟩

/-- **Linearization of a polynomial clutching function**, without a power of `z`. The bundle
clutched by the companion pencil of `p` is the sum of the bundle clutched by `p(z)` and `d` copies
of the pullback of `E`. -/
theorem nonempty_prodClutchingFunctor_obj_companionPencil_iso_biprod_pullback
    {b : Bicone fun _ : Fin (d + 1) ↦ E} (hb : b.IsBilimit) {p : (End E)[X]}
    (hp : p.natDegree ≤ d)
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback ContinuousMap.fst}
    (hφ : φ.hom = (polynomialEnd E p).asHom)
    {ψ : b.pt.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ b.pt.pullback ContinuousMap.fst}
    (hψ : ψ.hom = companionPencilHom hb p) :
    Nonempty ((prodClutchingFunctor ℂ sq hm).obj ⟨b.pt, b.pt, ψ⟩ ≅
      (prodClutchingFunctor ℂ sq hm).obj ⟨E, E, φ⟩ ⊞
        ⨁ fun _ : Fin d ↦ E.pullback (ContinuousMap.fst : C(X × T, X))) := by
  obtain ⟨e⟩ := nonempty_prodClutchingFunctor_obj_companionPencil_iso (sq := sq) (hm := hm) hb hp hφ
    hψ 0
  obtain ⟨e'⟩ := nonempty_prodClutchingFunctor_obj_refl_iso (sq := sq) (hm := hm) E
  simp only [circlePowIso_zero] at e
  exact ⟨e ≪≫ biprod.mapIso (.refl _) (biproduct.mapIso fun _ ↦ e')⟩

/-- **Additivity of the linearization.** Let `c` be a biproduct of finitely many bundles `E j`, and
`q` the direct sum of polynomials `p j` with coefficients endomorphisms of the `E j`. For every `k`,
the bundle clutched by `zᵏ` times the companion pencil of `q` is the sum of the bundles clutched by
`zᵏ` times the companion pencils of the `p j`, all with `d + 1` blocks. -/
theorem nonempty_prodClutchingFunctor_obj_companionPencil_iso_biproduct {J : Type} [Finite J]
    {E : J → FiniteRankAtlas ℂ X} {c : Bicone E} (hc : c.IsBilimit)
    {b : ∀ j, Bicone fun _ : Fin (d + 1) ↦ E j} (hb : ∀ j, (b j).IsBilimit)
    {b' : Bicone fun _ : Fin (d + 1) ↦ c.pt} (hb' : b'.IsBilimit)
    {p : ∀ j, (End (E j))[X]} {q : (End c.pt)[X]}
    (hq : ∀ k j, (q.coeff k).asHom ≫ c.«π» j = c.«π» j ≫ ((p j).coeff k).asHom)
    {ψ : ∀ j, (b j).pt.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅
      (b j).pt.pullback ContinuousMap.fst}
    (hψ : ∀ j, (ψ j).hom = companionPencilHom (hb j) (p j))
    {χ : b'.pt.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ b'.pt.pullback ContinuousMap.fst}
    (hχ : χ.hom = companionPencilHom hb' q) (k : ℤ) :
    Nonempty ((prodClutchingFunctor ℂ sq hm).obj ⟨_, _, χ ≪≫ circlePowIso _ k⟩ ≅
      ⨁ fun j ↦ (prodClutchingFunctor ℂ sq hm).obj ⟨_, _, ψ j ≪≫ circlePowIso _ k⟩) := by
  have := Fintype.ofFinite J
  -- Sums of `d + 1` copies commute with the biproduct over `J`: take the sums of copies of the
  -- projections and inclusions of `c`.
  let r (j : J) : b'.pt ⟶ (b j).pt := hb'.isColimit.desc (Cofan.mk _ fun i ↦ c.«π» j ≫ (b j).ι i)
  let s (j : J) : (b j).pt ⟶ b'.pt := (hb j).isColimit.desc (Cofan.mk _ fun i ↦ c.ι j ≫ b'.ι i)
  have hr (j : J) (i : Fin (d + 1)) : b'.ι i ≫ r j = c.«π» j ≫ (b j).ι i :=
    hb'.isColimit.fac _ ⟨i⟩
  have hs (j : J) (i : Fin (d + 1)) : (b j).ι i ≫ s j = c.ι j ≫ b'.ι i :=
    (hb j).isColimit.fac _ ⟨i⟩
  let B : Bicone fun j ↦ (b j).pt :=
    { pt := b'.pt
      «π» := r
      ι := s
      ι_π i j := (hb i).isColimit.hom_ext fun ⟨l⟩ ↦ by
        obtain rfl | h := eq_or_ne i j
        · simp [reassoc_of% hs, hr]
        · simp [reassoc_of% hs, hr, bicone_ι_π_ne_assoc c h, h] }
  have hB : B.IsBilimit := isBilimitOfTotal _ <| hb'.isColimit.hom_ext fun ⟨i⟩ ↦ by
    simpa [B, Preadditive.comp_sum, Preadditive.sum_comp, reassoc_of% hr, hs] using
      congrArg (· ≫ b'.ι i) (IsBilimit.total hc)
  have hπ (j : J) : pullbackMap .fst (B.«π» j) ≫ (ψ j ≪≫ circlePowIso _ k).hom =
      (χ ≪≫ circlePowIso _ k).hom ≫ pullbackMap .fst (B.«π» j) := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← circlePowIso_hom_naturality, hψ, hχ,
      reassoc_of% companionPencilHom_comp_pullbackMap hb' (hb j) (hr j) (hq · j)]
  exact nonempty_prodClutchingFunctor_obj_iso_biproduct
    (P := fun j ↦ ⟨_, _, ψ j ≪≫ circlePowIso _ k⟩) hB hB _ hπ

end Product

/-- **Bundles over `X × S²` are stably clutched by linear pencils.** Let `X` be a compact regular
space and `D` a complex bundle over `X × S²`. Then there are a bundle `E` over `X`, numbers `m` and
`d` and a polynomial `p` of degree at most `d` with coefficients endomorphisms of `E` such that `D`
plus `d` copies of the bundle clutched from `E` by `z⁻ᵐ` is clutched by `z⁻ᵐ` times the companion
pencil of `p`, which is linear in `z`. -/
theorem exists_companionPencil_nonempty_sphereClutchingFunctor_obj_iso [CompactSpace X]
    (D : FiniteRankAtlas ℂ (X × OnePoint ℂ)) :
    ∃ (E : FiniteRankAtlas ℂ X) (m d : ℕ) (p : (End E)[X])
      (ψ : (⨁ fun _ : Fin (d + 1) ↦ E).pullback (ContinuousMap.fst : C(X × Circle, X)) ≅
        (⨁ fun _ : Fin (d + 1) ↦ E).pullback ContinuousMap.fst),
      p.natDegree ≤ d ∧ ψ.hom = companionPencilHom (biproduct.isBilimit _) p ∧
        Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨_, _, ψ ≪≫ circlePowIso _ (-m)⟩ ≅
          D ⊞ ⨁ fun _ : Fin d ↦
            (sphereClutchingFunctor ℂ X).obj ⟨E, E, circlePowIso _ (-m)⟩) := by
  obtain ⟨E, f, -, ⟨e⟩⟩ := exists_sliceIso_eq_refl_and_nonempty_sphereClutchingFunctor_obj_iso D
  obtain ⟨m, p, φ, hφ, h⟩ := exists_polynomialEnd_finiteRankAtlasHomotopic f
  obtain ⟨ψ, hψ, -⟩ := exists_companionPencilHom_finiteRankAtlasHomotopic
    (biproduct.isBilimit fun _ : Fin (p.natDegree + 1) ↦ E) le_rfl hφ
  obtain ⟨e₁⟩ := nonempty_prodClutchingFunctor_obj_iso_of_finiteRankAtlasHomotopic
    (sq := OnePoint.isPushout_prod_disc X)
    (hm := isClosedEmbedding_circleToClosedBall zero_lt_one) h
  obtain ⟨e₂⟩ := nonempty_prodClutchingFunctor_obj_companionPencil_iso
    (sq := OnePoint.isPushout_prod_disc X)
    (hm := isClosedEmbedding_circleToClosedBall zero_lt_one)
    (biproduct.isBilimit _) le_rfl hφ hψ (-m)
  exact ⟨E, m, _, p, ψ, le_rfl, hψ, ⟨e₂ ≪≫ biprod.mapIso (e₁.symm ≪≫ e) (.refl _)⟩⟩

end TauCeti.FiniteRankAtlas
