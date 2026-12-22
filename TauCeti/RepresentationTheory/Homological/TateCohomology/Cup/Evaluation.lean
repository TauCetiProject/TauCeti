/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Product
public import TauCeti.RepresentationTheory.Rep.Ihom
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta

/-!
# The Tate cup product followed by evaluation

Let `G` be a finite group and let `M` and `N` be representations of `G` over `k`. The Tate cup
product followed by the evaluation `M ⊗ Homₖ(M, N) ⟶ N`, `m ⊗ f ↦ f m`, is a pairing

`Ĥᵖ(G, M) × Ĥ^q(G, Homₖ(M, N)) → Ĥ^r(G, N)` for `p + q = r`

(`TauCeti.TateCohomology.cupEv`). The class in degree zero of an equivariant map `φ : M ⟶ N` acts
by the map that `φ` induces on Tate cohomology (`TauCeti.TateCohomology.cupEv_zero_right`).

The main result is the rule for dimension shifting in `M`. A short exact sequence
`0 → M₁ → M₂ → M₃ → 0` split over `k` has a dual sequence
`0 → Homₖ(M₃, N) → Homₖ(M₂, N) → Homₖ(M₁, N) → 0`, and the connecting maps of the two sequences are
adjoint for the pairings up to sign: `⟨δ x, y⟩ = -(-1)ᵖ ⟨x, δ y⟩`
(`TauCeti.TateCohomology.cupEv_δ_left`). For `N = ℚ/ℤ` this rule carries Tate duality from one
degree to all degrees (Brown, Chapter VI, §7).

## Main definitions

* `TauCeti.TateCohomology.cupEv`: the cup product followed by evaluation.

## Main statements

* `TauCeti.TateCohomology.cupEv_zero_right`: the pairing with the degree-zero class of an
  equivariant map.
* `TauCeti.TateCohomology.cupEv_map_left`, `TauCeti.TateCohomology.cupEv_map_right`: naturality in
  `M` and in `N`.
* `TauCeti.TateCohomology.cupEv_δ_left`: the connecting maps of a `k`-split short exact sequence and
  of its dual are adjoint up to sign.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §7.
* H. Cartan and S. Eilenberg, *Homological Algebra*, Chapter XII.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.TateCohomology

/-- For a split exact sequence `A → B → C` of modules, with `f r + s g = 1` on `B`, the evaluation
on `B ⊗ Hom(B, N)` is the sum of those on `A ⊗ Hom(A, N)` and `C ⊗ Hom(C, N)`, at an element whose
images in `B ⊗ Hom(A, N)` and `C ⊗ Hom(B, N)` come from these two modules. -/
private theorem uncurry_add_uncurry {k A B C N : Type*} [CommRing k] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [AddCommGroup N] [Module k A] [Module k B] [Module k C]
    [Module k N]
    {f : A →ₗ[k] B} {g : B →ₗ[k] C} {r : B →ₗ[k] A} {s : C →ₗ[k] B}
    {fd : (B →ₗ[k] N) →ₗ[k] A →ₗ[k] N} {gd : (C →ₗ[k] N) →ₗ[k] B →ₗ[k] N}
    (hfd : ∀ ℓ a, fd ℓ a = ℓ (f a)) (hgd : ∀ ℓ b, gd ℓ b = ℓ (g b))
    (hrf : ∀ a, r (f a) = a) (hgs : ∀ c, g (s c) = c) (hrs : ∀ b, f (r b) + s (g b) = b)
    {u : TensorProduct k B (B →ₗ[k] N)} {v : TensorProduct k A (A →ₗ[k] N)}
    {w : TensorProduct k C (C →ₗ[k] N)}
    (hv : f.rTensor (A →ₗ[k] N) v = fd.lTensor B u)
    (hw : gd.lTensor C w = g.rTensor (B →ₗ[k] N) u) :
    TensorProduct.uncurry (.id k) C (C →ₗ[k] N) N LinearMap.id.flip w +
        TensorProduct.uncurry (.id k) A (A →ₗ[k] N) N LinearMap.id.flip v =
      TensorProduct.uncurry (.id k) B (B →ₗ[k] N) N LinearMap.id.flip u := by
  have key : TensorProduct.uncurry (.id k) C (C →ₗ[k] N) N LinearMap.id.flip ∘ₗ
          (LinearMap.lcomp k N s).lTensor C ∘ₗ g.rTensor (B →ₗ[k] N) +
        TensorProduct.uncurry (.id k) A (A →ₗ[k] N) N LinearMap.id.flip ∘ₗ
          r.rTensor (A →ₗ[k] N) ∘ₗ fd.lTensor B =
      TensorProduct.uncurry (.id k) B (B →ₗ[k] N) N LinearMap.id.flip :=
    TensorProduct.ext' fun b ℓ ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, TensorProduct.uncurry_apply, LinearMap.flip_apply,
        LinearMap.id_apply, LinearMap.lcomp_apply, hfd]
      rw [← map_add, add_comm, hrs]
  have h₁ : r.rTensor (A →ₗ[k] N) (f.rTensor (A →ₗ[k] N) v) = v := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show r ∘ₗ f = LinearMap.id from LinearMap.ext hrf, LinearMap.rTensor_id, LinearMap.id_apply]
  have h₂ : (LinearMap.lcomp k N s).lTensor C (gd.lTensor C w) = w := by
    have h : LinearMap.lcomp k N s ∘ₗ gd = LinearMap.id := LinearMap.ext fun ℓ ↦
      LinearMap.ext fun c ↦ (hgd ℓ (s c)).trans (congrArg ℓ (hgs c))
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h, LinearMap.lTensor_id,
      LinearMap.id_apply]
  rw [← key, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ← hv, ← hw, h₁, h₂]

variable {k G : Type u} [CommRing k] [Group G]

/-- The evaluation, with source and target in the form in which the cup product produces them. -/
private abbrev evHom (M N : Rep k G) : M ⊗ (ihom M).obj N ⟶ N := (ihom.ev M).app N

/-- For an invariant `f` of `Homₖ(M, N)`, the morphism `m ↦ m ⊗ f` followed by evaluation is `f`. -/
theorem tensorInvariant_comp_ev_hom_apply (M N : Rep k G) (f : ((ihom M).obj N).ρ.invariants)
    (m : M) :
    (Rep.tensorInvariant M f ≫ (ihom.ev M).app N : M ⟶ N).hom m =
      DFunLike.coe (F := M.V →ₗ[k] N.V) f.val m :=
  (congrArg (evHom M N).hom (Rep.tensorInvariant_hom_apply M f m)).trans
    ((LinearMap.congr_fun (Rep.ihom_ev_app_hom M N) (m ⊗ₜ[k] f.val)).trans
      (TensorProduct.lift.tmul _ _))

variable [Fintype G]

/-- **The cup product followed by evaluation**, `Ĥᵖ(G, M) × Ĥ^q(G, Homₖ(M, N)) → Ĥ^r(G, N)` for
`p + q = r`: the Tate cup product with values in `Ĥ^r(G, M ⊗ Homₖ(M, N))`, followed by the map
induced by `m ⊗ f ↦ f m`. -/
def cupEv (M N : Rep k G) (p q r : ℤ) (h : p + q = r) :
    tateCohomology M p →ₗ[k] tateCohomology ((ihom M).obj N) q →ₗ[k] tateCohomology N r :=
  (cup M ((ihom M).obj N) p q r h).compr₂
    ((tateCohomologyFunctor r).map (X := M ⊗ (ihom M).obj N) (Y := N) ((ihom.ev M).app N)).hom

/-- The pairing `cupEv` is the image of the cup product under the evaluation. -/
theorem cupEv_apply (M N : Rep k G) (p q r : ℤ) (h : p + q = r) (x : tateCohomology M p)
    (y : tateCohomology ((ihom M).obj N) q) :
    cupEv M N p q r h x y =
      (tateCohomologyFunctor r).map (X := M ⊗ (ihom M).obj N) (Y := N) ((ihom.ev M).app N)
        (cup M ((ihom M).obj N) p q r h x y) :=
  (rfl)

/-- **The pairing with a class of degree zero**: if the invariant `f` of `Homₖ(M, N)` is the
equivariant map `φ`, then `⟨x, [f]⟩` is the image of `x` under the map induced by `φ`. -/
theorem cupEv_zero_right {M N : Rep k G} (φ : M ⟶ N) (f : ((ihom M).obj N).ρ.invariants)
    (hf : ∀ m, φ.hom m = DFunLike.coe (F := M.V →ₗ[k] N.V) f.val m) (p : ℤ) (h : p + 0 = p)
    (x : tateCohomology M p) :
    cupEv M N p 0 p h x (H0π _ f) = (tateCohomologyFunctor p).map φ x := by
  obtain rfl : Rep.tensorInvariant M f ≫ evHom M N = φ :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun m ↦
      (tensorInvariant_comp_ev_hom_apply M N f m).trans (hf m).symm
  rw [cupEv_apply, cup_zero_right, cupH0_H0π]
  exact (ConcreteCategory.congr_hom ((tateCohomologyFunctor p).map_comp
    (Rep.tensorInvariant M f) (evHom M N)) x).symm

/-- The pairing is natural in the second representation. -/
theorem cupEv_map_right (M : Rep k G) {N N' : Rep k G} (φ : N ⟶ N') (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology M p) (y : tateCohomology ((ihom M).obj N) q) :
    cupEv M N' p q r h x ((tateCohomologyFunctor q).map ((ihom M).map φ) y) =
      (tateCohomologyFunctor r).map φ (cupEv M N p q r h x y) := by
  have hev : M ◁ (ihom M).map φ ≫ evHom M N' = evHom M N ≫ φ := (ihom.ev M).naturality φ
  have e := congrArg (tateCohomologyFunctor r).map hev
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [cupEv_apply, cupEv_apply, cup_map_right]
  exact ConcreteCategory.congr_hom e _

/-- The pairing is natural in the first representation: a morphism `φ : M ⟶ M'` and precomposition
with `φ` are adjoint. -/
theorem cupEv_map_left {M M' : Rep k G} (φ : M ⟶ M') (N : Rep k G) (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology M p) (y : tateCohomology ((ihom M').obj N) q) :
    cupEv M' N p q r h ((tateCohomologyFunctor p).map φ x) y =
      cupEv M N p q r h x
        ((tateCohomologyFunctor q).map ((MonoidalClosed.pre φ).app N) y) := by
  have hev : M ◁ (MonoidalClosed.pre φ).app N ≫ evHom M N = φ ▷ (ihom M').obj N ≫ evHom M' N :=
    MonoidalClosed.id_tensor_pre_app_comp_ev φ N
  have e := congrArg (tateCohomologyFunctor r).map hev
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [cupEv_apply, cupEv_apply, cup_map_right, cup_map_left]
  exact (ConcreteCategory.congr_hom e _).symm

/-! ### The connecting maps of a sequence and of its dual -/

/- Proof of `cupEv_δ_left` for `S : 0 → M₁ → M₂ → M₃ → 0` with dual `S'`. Both sides come from
`z = x ∪ y` in `Ĥⁿ(G, M₃ ⊗ Homₖ(M₁, N))`, through the connecting maps of `S ⊗ Homₖ(M₁, N)` and of
`M₃ ⊗ S'`. The kernel sequence of `M₂ ⊗ Homₖ(M₂, N) → M₃ ⊗ Homₖ(M₁, N)` maps to both sequences, and
on its kernel the evaluation of `M₂` is the sum of those of `M₁` and `M₃`
(`comp_evHom_add_comp_evHom`). So the two images of `z` in `Ĥⁿ⁺¹(G, N)` are opposite to each other
(`map_δ_add_map_δ_eq_zero`). -/

/-- Let `a : R ⟶ T₁` and `b : R ⟶ T₂` be morphisms of short exact sequences. If the sum of two
morphisms `u` and `v` from the first terms of `T₁` and `T₂` to `N` extends from the first to the
middle term of `R`, then the two connecting maps, followed by `u` and `v`, have sum zero on the
classes that come from `R`. -/
theorem map_δ_add_map_δ_eq_zero {R T₁ T₂ : ShortComplex (Rep k G)} (hR : R.ShortExact)
    (h₁ : T₁.ShortExact) (h₂ : T₂.ShortExact) (a : R ⟶ T₁) (b : R ⟶ T₂) {N : Rep k G}
    (u : T₁.X₁ ⟶ N) (v : T₂.X₁ ⟶ N) (w : R.X₂ ⟶ N) (h : a.τ₁ ≫ u + b.τ₁ ≫ v = R.f ≫ w) (n : ℤ)
    {z : tateCohomology R.X₃ n} {z₁ : tateCohomology T₁.X₃ n} {z₂ : tateCohomology T₂.X₃ n}
    (hz₁ : (tateCohomologyFunctor n).map a.τ₃ z = z₁)
    (hz₂ : (tateCohomologyFunctor n).map b.τ₃ z = z₂) :
    (tateCohomologyFunctor (n + 1)).map u (_root_.TateCohomology.δ h₁ n z₁) +
      (tateCohomologyFunctor (n + 1)).map v (_root_.TateCohomology.δ h₂ n z₂) = 0 := by
  subst hz₁ hz₂
  have : (tateCohomologyFunctor (R := k) (G := G) (n + 1)).Additive :=
    inferInstanceAs (_root_.tateComplexFunctor k G ⋙
      HomologicalComplex.homologyFunctor _ _ (n + 1)).Additive
  have e : (tateCohomologyFunctor n).map a.τ₃ ≫ _root_.TateCohomology.δ h₁ n ≫
        (tateCohomologyFunctor (n + 1)).map u +
      (tateCohomologyFunctor n).map b.τ₃ ≫ _root_.TateCohomology.δ h₂ n ≫
        (tateCohomologyFunctor (n + 1)).map v = 0 := by
    rw [← Category.assoc, ← Category.assoc, ← _root_.TateCohomology.δ_naturality hR h₁ a n,
      ← _root_.TateCohomology.δ_naturality hR h₂ b n, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, ← Preadditive.comp_add, ← Functor.map_add, h,
      Functor.map_comp, ← Category.assoc, _root_.TateCohomology.δ_map, Limits.zero_comp]
  exact ConcreteCategory.congr_hom e z

omit [Fintype G] in
/-- A `k`-linear retraction of the first map of a short exact sequence has a complementary
`k`-linear section of the last map. -/
private theorem exists_section_add_eq {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom) :
    ∃ s : S.X₃.V →ₗ[k] S.X₂.V, (∀ c, S.g.hom (s c) = c) ∧
      ∀ v, S.f.hom (r v) + s (S.g.hom v) = v := by
  have := hS.epi_g
  have hfg := (exact_iff_function_exact S).1 hS.exact
  obtain ⟨s, hs⟩ := exists_rightInverse_of_leftInverse hS.exact hr
  refine ⟨(LinearMap.id - S.f.hom.toLinearMap ∘ₗ r) ∘ₗ s, fun c ↦ ?_, fun v ↦ ?_⟩
  · have h : S.g.hom (s c - S.f.hom (r (s c))) = c := by
      rw [map_sub, hfg.apply_apply_eq_zero, sub_zero, hs c]
    exact h
  · obtain ⟨m, hm⟩ := (hfg (v - s (S.g.hom v))).1 (by rw [map_sub, hs (S.g.hom v), sub_self])
    have h₁ : S.f.hom (r (v - s (S.g.hom v))) = v - s (S.g.hom v) := by rw [← hm, hr m]
    rw [map_sub, map_sub] at h₁
    have h₂ : S.f.hom (r v) + (s (S.g.hom v) - S.f.hom (r (s (S.g.hom v)))) = v := by
      rw [add_sub_left_comm, h₁, add_sub_cancel]
    exact h₂

omit [Fintype G] in
/-- On an object `K` over `M₂ ⊗ Homₖ(M₂, N)` that maps compatibly to `M₁ ⊗ Homₖ(M₁, N)` and
`M₃ ⊗ Homₖ(M₃, N)`, the evaluation of `M₂` is the sum of those of `M₃` and `M₁`. -/
private theorem comp_evHom_add_comp_evHom {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom) (N : Rep k G) {K : Rep k G}
    (ι : K ⟶ S.X₂ ⊗ (ihom S.X₂).obj N) (a : K ⟶ S.X₃ ⊗ (ihom S.X₃).obj N)
    (b : K ⟶ S.X₁ ⊗ (ihom S.X₁).obj N)
    (ha : a ≫ S.X₃ ◁ (MonoidalClosed.pre S.g).app N = ι ≫ S.g ▷ (ihom S.X₂).obj N)
    (hb : b ≫ S.f ▷ (ihom S.X₁).obj N = ι ≫ S.X₂ ◁ (MonoidalClosed.pre S.f).app N) :
    a ≫ evHom S.X₃ N + b ≫ evHom S.X₁ N = ι ≫ evHom S.X₂ N := by
  obtain ⟨s, hs, hrs⟩ := exists_section_add_eq hS hr
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
  have hv : (S.f ▷ (ihom S.X₁).obj N).hom (b.hom x) =
      (S.X₂ ◁ (MonoidalClosed.pre S.f).app N).hom (ι.hom x) :=
    congrArg (fun t : K ⟶ S.X₂ ⊗ (ihom S.X₁).obj N ↦ t.hom.toLinearMap x) hb
  have hw : (S.X₃ ◁ (MonoidalClosed.pre S.g).app N).hom (a.hom x) =
      (S.g ▷ (ihom S.X₂).obj N).hom (ι.hom x) :=
    congrArg (fun t : K ⟶ S.X₃ ⊗ (ihom S.X₂).obj N ↦ t.hom.toLinearMap x) ha
  exact (congrArg₂ (· + ·) (LinearMap.congr_fun (Rep.ihom_ev_app_hom S.X₃ N) (a.hom x))
    (LinearMap.congr_fun (Rep.ihom_ev_app_hom S.X₁ N) (b.hom x))).trans
    ((uncurry_add_uncurry (k := k) (A := S.X₁.V) (B := S.X₂.V) (C := S.X₃.V) (N := N.V)
      (f := S.f.hom.toLinearMap) (g := S.g.hom.toLinearMap) (r := r) (s := s)
      (fd := ((MonoidalClosed.pre S.f).app N).hom.toLinearMap)
      (gd := ((MonoidalClosed.pre S.g).app N).hom.toLinearMap)
      (Rep.pre_app_hom_apply S.f N) (Rep.pre_app_hom_apply S.g N) hr hs hrs hv hw).trans
    (LinearMap.congr_fun (Rep.ihom_ev_app_hom S.X₂ N) (ι.hom x)).symm)

/-- The connecting maps of `M₃ ⊗ S'` and of `S ⊗ Homₖ(M₁, N)`, followed by the evaluations, are
opposite to each other. -/
private theorem map_evHom_δ_add_map_evHom_δ {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom) (N : Rep k G) (n : ℤ)
    (h₁ : ((ihomShortComplex S N).map (tensorLeft S.X₃)).ShortExact)
    (h₂ : (S.map (tensorRight ((ihom S.X₁).obj N))).ShortExact)
    (z : tateCohomology (S.X₃ ⊗ (ihom S.X₁).obj N) n) :
    (tateCohomologyFunctor (n + 1)).map (evHom S.X₃ N) (_root_.TateCohomology.δ h₁ n z) +
      (tateCohomologyFunctor (n + 1)).map (evHom S.X₁ N) (_root_.TateCohomology.δ h₂ n z) = 0 := by
  have := hS.epi_g
  let U := ihomShortComplex S N
  have : Epi (S.g ▷ U.X₂) := (shortExact_map_tensorRight_of_leftInverse hS.exact U.X₂ hr).epi_g
  have : Epi (S.X₃ ◁ U.g) := h₁.epi_g
  have := h₁.mono_f
  have := h₂.mono_f
  let P : S.X₂ ⊗ U.X₂ ⟶ S.X₃ ⊗ U.X₃ := S.g ▷ U.X₂ ≫ S.X₃ ◁ U.g
  have : Epi P := epi_comp _ _
  let R := ShortComplex.kernelSequence P
  let a : R ⟶ U.map (tensorLeft S.X₃) := ShortComplex.homMk
    (h₁.exact.lift (R.f ≫ S.g ▷ U.X₂) ((Category.assoc _ _ _).trans R.zero))
    (S.g ▷ U.X₂) (𝟙 _) (h₁.exact.lift_f _ _) (Category.comp_id _).symm
  let b : R ⟶ S.map (tensorRight U.X₃) := ShortComplex.homMk
    (h₂.exact.lift (R.f ≫ S.X₂ ◁ U.g) ((Category.assoc _ _ _).trans
      ((congrArg (R.f ≫ ·) (whisker_exchange S.g U.g)).trans R.zero)))
    (S.X₂ ◁ U.g) (𝟙 _) (h₂.exact.lift_f _ _)
    ((whisker_exchange S.g U.g).trans (Category.comp_id _).symm)
  -- `a.τ₃` and `b.τ₃` are identities by construction.
  have hz : (tateCohomologyFunctor n).map (𝟙 (S.X₃ ⊗ (ihom S.X₁).obj N)) z = z :=
    ConcreteCategory.congr_hom ((tateCohomologyFunctor n).map_id _) z
  exact map_δ_add_map_δ_eq_zero (TauCeti.kernelSequence_shortExact P) h₁ h₂ a b
    (evHom S.X₃ N) (evHom S.X₁ N) (evHom S.X₂ N)
    (comp_evHom_add_comp_evHom hS hr N R.f a.τ₁ b.τ₁ a.comm₁₂ b.comm₁₂) n hz hz

/-- The pairing with a connecting map in the first variable, through the cup product in
`M₃ ⊗ Homₖ(M₁, N)`. -/
private theorem cupEv_δ_left_eq_map {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom) (N : Rep k G)
    (h₂ : (S.map (tensorRight ((ihom S.X₁).obj N))).ShortExact) {p q : ℤ}
    (h : p + 1 + q = p + q + 1) (x : tateCohomology S.X₃ p)
    (y : tateCohomology ((ihom S.X₁).obj N) q) :
    cupEv S.X₁ N (p + 1) q (p + q + 1) h (_root_.TateCohomology.δ hS p x) y =
      (tateCohomologyFunctor (p + q + 1)).map (evHom S.X₁ N) (_root_.TateCohomology.δ h₂ (p + q)
        (cup S.X₃ ((ihom S.X₁).obj N) p q (p + q) rfl x y)) := by
  have e := δ_cup_of_leftInverse hS hr ((ihom S.X₁).obj N) (rfl : p + q = p + q) x y
  rw [cupEv_apply]
  exact congrArg ((tateCohomologyFunctor (p + q + 1)).map (evHom S.X₁ N)) e.symm

/-- The pairing with a connecting map of the dual sequence in the second variable, through the cup
product in `M₃ ⊗ Homₖ(M₁, N)`. -/
private theorem cupEv_δ_right_eq_map {S : ShortComplex (Rep k G)}
    {s : S.X₃.V →ₗ[k] S.X₂.V} (hs : Function.RightInverse s S.g.hom) (N : Rep k G)
    (hS' : (ihomShortComplex S N).ShortExact)
    (h₁ : ((ihomShortComplex S N).map (tensorLeft S.X₃)).ShortExact) {p q : ℤ}
    (h : p + (q + 1) = p + q + 1) (x : tateCohomology S.X₃ p)
    (y : tateCohomology ((ihom S.X₁).obj N) q) :
    cupEv S.X₃ N p (q + 1) (p + q + 1) h x (_root_.TateCohomology.δ hS' q y) =
      p.negOnePow • (tateCohomologyFunctor (p + q + 1)).map (evHom S.X₃ N)
        (_root_.TateCohomology.δ h₁ (p + q)
          (cup S.X₃ ((ihom S.X₁).obj N) p q (p + q) rfl x y)) :=
  (congrArg ((tateCohomologyFunctor (p + q + 1)).map (evHom S.X₃ N))
    (cup_δ_of_leftInverse S.X₃ hS' (leftInverse_pre S.g N hs) rfl x y)).trans
      (map_zsmul_unit _ _ _)

/-- **The connecting maps of a sequence and of its dual are adjoint up to sign.** For a short exact
sequence `0 → M₁ → M₂ → M₃ → 0` whose first map has a `k`-linear retraction, `x` of degree `p` in
`M₃` and `y` of degree `q` in `Homₖ(M₁, N)`, `⟨δ x, y⟩ = -(-1)ᵖ ⟨x, δ y⟩`, where the second `δ` is
the connecting map of the dual sequence
`0 → Homₖ(M₃, N) → Homₖ(M₂, N) → Homₖ(M₁, N) → 0`. -/
theorem cupEv_δ_left {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom) (N : Rep k G)
    (hS' : (ihomShortComplex S N).ShortExact) {p q n : ℤ} (h : p + 1 + q = n)
    (x : tateCohomology S.X₃ p) (y : tateCohomology ((ihom S.X₁).obj N) q) :
    cupEv S.X₁ N (p + 1) q n h (_root_.TateCohomology.δ hS p x) y =
      (-p.negOnePow) • cupEv S.X₃ N p (q + 1) n (by omega) x (_root_.TateCohomology.δ hS' q y) := by
  obtain rfl : n = p + q + 1 := by omega
  have := hS.epi_g
  have := hS'.epi_g
  obtain ⟨s, hs⟩ := exists_rightInverse_of_leftInverse hS.exact hr
  have h₁ : ((ihomShortComplex S N).map (tensorLeft S.X₃)).ShortExact :=
    shortExact_map_tensorLeft_of_leftInverse hS'.exact S.X₃ (leftInverse_pre S.g N hs)
  have h₂ : (S.map (tensorRight ((ihom S.X₁).obj N))).ShortExact :=
    shortExact_map_tensorRight_of_leftInverse hS.exact _ hr
  have hε : ∀ t : tateCohomology N (p + q + 1), (-p.negOnePow) • p.negOnePow • t = -t := fun t ↦ by
    rw [Units.neg_smul, smul_smul, Int.units_mul_self, one_smul]
  exact (cupEv_δ_left_eq_map hS hr N h₂ h x y).trans <|
    (eq_neg_of_add_eq_zero_right (map_evHom_δ_add_map_evHom_δ hS hr N (p + q) h₁ h₂ _)).trans <|
      (hε _).symm.trans (congrArg ((-p.negOnePow) • ·)
        (cupEv_δ_right_eq_map hs N hS' h₁ (by omega) x y).symm)

end TauCeti.TateCohomology
