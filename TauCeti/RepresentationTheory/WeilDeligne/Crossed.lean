/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.RepresentationTheory.WeilDeligne.Special
import TauCeti.GroupTheory.CrossedCocycle.Continuous

/-!
# Weil–Deligne parameters with values in a group with a finite Galois action

Let `Ĥ` be the dual group of a reductive group over a local field. The Weil group `W` acts on `Ĥ`
through a finite quotient `Q`. Over a `ℚ_ℓ`-algebra `Λ`, a **Weil–Deligne parameter** is a pair
`(c, N)` of a crossed cocycle `c : W → Ĥ(Λ)`, which is trivial on an open subgroup, and an element
`N` of the nilpotent cone of `Lie(Ĥ) ⊗ Λ` such that

  `Ad (c w) (w • N) = q ^ (-deg w) • N`.

This file defines these pairs and the gauge action of `Ĥ(Λ)` on them,
`h • (c, N) = (h • c, Ad h N)`. The data on which the definition depends are a group `Q` with a
topology that acts on a group `H`, a continuous homomorphism `η : W → Q`, a representation `Ad` of
`H ⋊ Q` on a module `𝔤`, a subset `𝒩` of `𝔤` and a character `χ` of `W`. The relation is then
`Ad (c w, η w) N = χ w • N`: the monodromy lies in the `χ`-eigenspace of the representation of `W`
attached to `c`. The gauge action has the additional hypothesis that `Q` is discrete.

For `H = GL(V)`, the trivial group `Q` and the conjugation action on `End V` with its nilpotent
endomorphisms, these are the parameters `TauCeti.WeilDeligneParameter`
(`TauCeti.CrossedWeilDeligneParameter.equivWeilDeligneParameter`). The comparison uses the
arithmetic degree, which is the negative of the geometric degree `deg` above. Both conventions give
the same character `χ`.

## Main definitions

* `TauCeti.CrossedWeilDeligneParameter`: Weil–Deligne parameters for `H ⋊ Q`.
* `TauCeti.CrossedWeilDeligneParameter.gauge`: the gauge action of `H`.
* `TauCeti.CrossedWeilDeligneParameter.ofCocycle`: the parameter with monodromy zero.
* `TauCeti.CrossedWeilDeligneParameter.map`: change of coefficients. It is functorial and commutes
  with gauge, and it sends parameters with monodromy zero to such parameters.
* `TauCeti.CrossedWeilDeligneParameter.equivWeilDeligneParameter`: the comparison for `GL(V)`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4](https://arxiv.org/abs/2102.13459)
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1.
-/

public section

namespace TauCeti

open SemidirectProduct (inl)

variable {W H Q Λ 𝔤 : Type*} [Group W] [TopologicalSpace W] [Group H] [Group Q]
  [TopologicalSpace Q] {β : Q →* MulAut H} [CommRing Λ] [AddCommGroup 𝔤] [Module Λ 𝔤]

/-- A **Weil–Deligne parameter** for a group `H` with an action `β` of a group `Q` with a topology,
where `W` acts through the continuous homomorphism `η : W → Q`: a crossed cocycle of `W` in `H`
which is trivial on an open subgroup, and an element `N ∈ 𝒩` on which `w` acts through
`Ad (c w, η w)` as the scalar `χ w`. In the case of interest `Ad` is the action of `H ⋊ Q` on the
Lie algebra of `H`, `𝒩` is the nilpotent cone and `χ w = q ^ (-deg w)` for the geometric degree. -/
@[ext]
structure CrossedWeilDeligneParameter (β : Q →* MulAut H) (η : W →ₜ* Q)
    (Ad : Representation Λ (H ⋊[β] Q) 𝔤) (𝒩 : Set 𝔤) (χ : W →* Λˣ) where
  /-- The crossed cocycle of a parameter. -/
  cocycle : CrossedCocycle (β.comp η.toMonoidHom)
  /-- The crossed cocycle is trivial on an open subgroup. -/
  exists_openSubgroup : ∃ U : OpenSubgroup W, ∀ w ∈ U, cocycle w = 1
  /-- The monodromy of a parameter. -/
  monodromy : 𝔤
  /-- The monodromy is in the given cone. -/
  monodromy_mem : monodromy ∈ 𝒩
  /-- An element `w` scales the monodromy by `χ w`. -/
  apply_monodromy (w : W) : Ad (cocycle.toSemidirectHom w) monodromy = (χ w : Λ) • monodromy

namespace CrossedWeilDeligneParameter

variable {η : W →ₜ* Q} {Ad : Representation Λ (H ⋊[β] Q) 𝔤} {𝒩 : Set 𝔤} {χ : W →* Λˣ}

section Gauge

variable [DiscreteTopology Q] (h𝒩 : ∀ h : H, Set.MapsTo (Ad (inl h)) 𝒩 𝒩)

/-- **Gauge** by `h : H` sends `(c, N)` to `(h • c, Ad h N)`. -/
def gauge (h : H) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    CrossedWeilDeligneParameter β η Ad 𝒩 χ where
  cocycle := h • D.cocycle
  exists_openSubgroup := CrossedCocycle.exists_openSubgroup_smul h D.exists_openSubgroup
  monodromy := Ad (inl h) D.monodromy
  monodromy_mem := h𝒩 h D.monodromy_mem
  apply_monodromy w := by
    simp [CrossedCocycle.toSemidirectHom_smul, mul_apply_eq_comp, D.apply_monodromy]

@[simp]
theorem cocycle_gauge (h : H) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    (D.gauge h𝒩 h).cocycle = h • D.cocycle :=
  (rfl)

@[simp]
theorem monodromy_gauge (h : H) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    (D.gauge h𝒩 h).monodromy = Ad (inl h) D.monodromy :=
  (rfl)

@[simp]
theorem gauge_one (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) : D.gauge h𝒩 1 = D := by
  ext <;> simp

theorem gauge_mul (h h' : H) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    D.gauge h𝒩 (h * h') = (D.gauge h𝒩 h').gauge h𝒩 h := by
  ext <;> simp [mul_assoc]

end Gauge

section OfCocycle

variable (Ad χ) (h0 : (0 : 𝔤) ∈ 𝒩)

/-- The parameter with monodromy zero of a crossed cocycle which is trivial on an open subgroup. -/
def ofCocycle (c : CrossedCocycle (β.comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) : CrossedWeilDeligneParameter β η Ad 𝒩 χ where
  cocycle := c
  exists_openSubgroup := hc
  monodromy := 0
  monodromy_mem := h0
  apply_monodromy w := by simp

@[simp]
theorem cocycle_ofCocycle (c : CrossedCocycle (β.comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) : (ofCocycle Ad χ h0 c hc).cocycle = c :=
  (rfl)

@[simp]
theorem monodromy_ofCocycle (c : CrossedCocycle (β.comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) : (ofCocycle Ad χ h0 c hc).monodromy = 0 :=
  (rfl)

/-- A parameter comes from its crossed cocycle exactly when its monodromy is zero. -/
theorem ofCocycle_cocycle_eq_iff (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    ofCocycle Ad χ h0 D.cocycle D.exists_openSubgroup = D ↔ D.monodromy = 0 :=
  ⟨fun h ↦ by rw [← h, monodromy_ofCocycle], fun h ↦ by ext <;> simp [h]⟩

/-- The gauge action on parameters with monodromy zero is the gauge action on crossed cocycles. -/
theorem gauge_ofCocycle [DiscreteTopology Q] (h𝒩 : ∀ h : H, Set.MapsTo (Ad (inl h)) 𝒩 𝒩) (h : H)
    (c : CrossedCocycle (β.comp η.toMonoidHom)) (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) :
    (ofCocycle Ad χ h0 c hc).gauge h𝒩 h =
      ofCocycle Ad χ h0 (h • c) (CrossedCocycle.exists_openSubgroup_smul h hc) := by
  ext <;> simp

end OfCocycle

section Map

variable {H' Λ' 𝔤' : Type*} [Group H'] {β' : Q →* MulAut H'} [CommRing Λ'] [AddCommGroup 𝔤']
  [Module Λ' 𝔤'] {Ad' : Representation Λ' (H' ⋊[β'] Q) 𝔤'} {𝒩' : Set 𝔤'} {χ' : W →* Λ'ˣ}
  {σ : Λ →+* Λ'}

/-- **Change of coefficients.** A `Q`-equivariant homomorphism `f : H → H'` and a compatible
semilinear map `g : 𝔤 → 𝔤'`, which maps the cone `𝒩` to `𝒩'`, send `(c, N)` to `(f ∘ c, g N)`. -/
def map (f : H →* H') (hf : ∀ q x, f (β q x) = β' q (f x)) (g : 𝔤 →ₛₗ[σ] 𝔤')
    (hg : ∀ x N, g (Ad x N) = Ad' ⟨f x.left, x.right⟩ (g N)) (h𝒩 : Set.MapsTo g 𝒩 𝒩')
    (hχ : ∀ w, σ (χ w) = χ' w) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    CrossedWeilDeligneParameter β' η Ad' 𝒩' χ' where
  cocycle := D.cocycle.map f fun w ↦ hf (η w)
  exists_openSubgroup :=
    have ⟨U, hU⟩ := D.exists_openSubgroup
    ⟨U, fun w hw ↦ by simp [hU w hw]⟩
  monodromy := g D.monodromy
  monodromy_mem := h𝒩 D.monodromy_mem
  apply_monodromy w := by
    have h := congrArg g (D.apply_monodromy w)
    rw [hg, map_smulₛₗ, hχ] at h
    rw [← h]
    congr 2
    ext <;> simp

section

variable (f : H →* H') (hf : ∀ q x, f (β q x) = β' q (f x)) (g : 𝔤 →ₛₗ[σ] 𝔤')
  (hg : ∀ x N, g (Ad x N) = Ad' ⟨f x.left, x.right⟩ (g N)) (h𝒩 : Set.MapsTo g 𝒩 𝒩')
  (hχ : ∀ w, σ (χ w) = χ' w)

@[simp]
theorem cocycle_map (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    (D.map f hf g hg h𝒩 hχ).cocycle = D.cocycle.map f fun w ↦ hf (η w) :=
  (rfl)

@[simp]
theorem monodromy_map (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    (D.map f hf g hg h𝒩 hχ).monodromy = g D.monodromy :=
  (rfl)

/-- Change of coefficients sends a parameter with monodromy zero to a parameter with monodromy
zero. -/
@[simp]
theorem map_ofCocycle (h0 : (0 : 𝔤) ∈ 𝒩) (c : CrossedCocycle (β.comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup W, ∀ w ∈ U, c w = 1) :
    (ofCocycle Ad χ h0 c hc).map f hf g hg h𝒩 hχ =
      ofCocycle Ad' χ' (map_zero g ▸ h𝒩 h0) (c.map f fun w ↦ hf (η w))
        (hc.imp fun _ hU w hw ↦ by simp [hU w hw]) := by
  ext <;> simp

/-- Change of coefficients commutes with gauge. -/
theorem map_gauge [DiscreteTopology Q] (hAd : ∀ h : H, Set.MapsTo (Ad (inl h)) 𝒩 𝒩)
    (hAd' : ∀ h : H', Set.MapsTo (Ad' (inl h)) 𝒩' 𝒩') (h : H)
    (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    (D.gauge hAd h).map f hf g hg h𝒩 hχ = (D.map f hf g hg h𝒩 hχ).gauge hAd' (f h) := by
  ext
  · simp
  · exact hg (inl h) D.monodromy

/-- Change of coefficients along two maps in succession is change of coefficients along their
composite. -/
theorem map_map {H'' Λ'' 𝔤'' : Type*} [Group H''] {β'' : Q →* MulAut H''} [CommRing Λ'']
    [AddCommGroup 𝔤''] [Module Λ'' 𝔤''] {Ad'' : Representation Λ'' (H'' ⋊[β''] Q) 𝔤''}
    {𝒩'' : Set 𝔤''} {χ'' : W →* Λ''ˣ} {σ' : Λ' →+* Λ''} {τ : Λ →+* Λ''} [RingHomCompTriple σ σ' τ]
    (f' : H' →* H'') (hf' : ∀ q x, f' (β' q x) = β'' q (f' x)) (g' : 𝔤' →ₛₗ[σ'] 𝔤'')
    (hg' : ∀ x N, g' (Ad' x N) = Ad'' ⟨f' x.left, x.right⟩ (g' N)) (h𝒩' : Set.MapsTo g' 𝒩' 𝒩'')
    (hχ' : ∀ w, σ' (χ' w) = χ'' w) (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    (D.map f hf g hg h𝒩 hχ).map f' hf' g' hg' h𝒩' hχ' =
      D.map (f'.comp f) (fun q x ↦ by simp [hf, hf']) (g'.comp g) (fun x N ↦ by simp [hg, hg'])
        (h𝒩'.comp h𝒩)
        fun w ↦ by rw [← RingHomCompTriple.comp_apply (σ₁₂ := σ) (σ₂₃ := σ'), hχ, hχ'] := by
  ext <;> simp

end

/-- Change of coefficients along the identity maps is the identity. -/
@[simp]
theorem map_id (D : CrossedWeilDeligneParameter β η Ad 𝒩 χ) :
    D.map (MonoidHom.id H) (fun _ _ ↦ rfl) (LinearMap.id : 𝔤 →ₗ[Λ] 𝔤) (fun _ _ ↦ rfl)
      (Set.mapsTo_id 𝒩) (fun _ ↦ rfl) = D := by
  ext <;> simp

end Map

/-! ### The comparison for `GL(V)` -/

section GeneralLinear

section ConjRepresentation

variable {E V : Type*} [CommSemiring E] [AddCommMonoid V] [Module E V]

variable (E V) in
/-- The conjugation action of `GL(V)` on the endomorphisms of `V`, as a representation of the
semidirect product with the trivial group. -/
def conjRepresentation : Representation E
    (LinearMap.GeneralLinearGroup E V ⋊[(1 : Unit →* MulAut _)] Unit) (Module.End E V) :=
  let ρ : Representation E (LinearMap.GeneralLinearGroup E V ⋊[(1 : Unit →* MulAut _)] Unit) V :=
    (Units.coeHom _).comp ((MonoidHom.fst _ Unit).comp SemidirectProduct.mulEquivProd.toMonoidHom)
  ρ.linHom ρ

@[simp]
theorem conjRepresentation_apply
    (x : LinearMap.GeneralLinearGroup E V ⋊[(1 : Unit →* MulAut _)] Unit) (N : Module.End E V) :
    conjRepresentation E V x N =
      x.left * N * ((x.left⁻¹ : LinearMap.GeneralLinearGroup E V) : Module.End E V) :=
  -- The first factor of `x⁻¹` is `x.left⁻¹`, because the trivial group acts trivially.
  (Representation.linHom_apply _ _ x N).trans (mul_assoc _ _ _).symm

end ConjRepresentation

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [SeparatelyContinuousMul W]

/-- **The comparison with Weil–Deligne parameters on a vector space.** For `H = GL(V)`, the trivial
group `Q`, the conjugation action on `End V` and its nilpotent endomorphisms, the parameters of this
file are the raw Weil–Deligne parameters on `V`. Here `deg` is the arithmetic degree. It is the
negative of the geometric degree in the docstring of `CrossedWeilDeligneParameter`, so the character
`χ w = q ^ deg w` is the same. -/
def equivWeilDeligneParameter (deg : W →* Multiplicative ℤ) {q : ℕ} (hq : (q : E) ≠ 0) :
    CrossedWeilDeligneParameter (1 : Unit →* MulAut (LinearMap.GeneralLinearGroup E V))
      (1 : W →ₜ* Unit) (conjRepresentation E V) {N | IsNilpotent N}
      (WeilDeligneParameter.omega deg hq) ≃
      WeilDeligneParameter E W V deg q where
  toFun D :=
    -- The action of `W` through the trivial group is the trivial homomorphism by definition.
    { r := (Units.coeHom _).comp (CrossedCocycle.equivMonoidHom D.cocycle)
      isOpen_ker := by
        obtain ⟨U, hU⟩ := D.exists_openSubgroup
        refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun w hw ↦ ?_) U.isOpen
        have h : CrossedCocycle.equivMonoidHom D.cocycle w = 1 :=
          (CrossedCocycle.equivMonoidHom_apply D.cocycle w).trans (hU w hw)
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, h, map_one]
      N := D.monodromy
      isNilpotent_N := D.monodromy_mem
      conj_N := fun w ↦ by simpa using D.apply_monodromy w }
  invFun D :=
    { cocycle := CrossedCocycle.equivMonoidHom.symm D.r.toHomUnits
      exists_openSubgroup := ⟨⟨D.r.ker, D.isOpen_ker⟩, fun w hw ↦
        (CrossedCocycle.equivMonoidHom_symm_apply D.r.toHomUnits w).trans <|
          Units.ext ((MonoidHom.coe_toHomUnits D.r w).trans (MonoidHom.mem_ker.mp hw))⟩
      monodromy := D.N
      monodromy_mem := D.isNilpotent_N
      apply_monodromy := fun w ↦ by
        have h : CrossedCocycle.equivMonoidHom.symm D.r.toHomUnits w = D.r.toHomUnits w :=
          CrossedCocycle.equivMonoidHom_symm_apply _ w
        rw [conjRepresentation_apply, CrossedCocycle.left_toSemidirectHom,
          WeilDeligneParameter.coe_omega_apply]
        have hN := D.conj_N w
        rw [← MonoidHom.coe_toHomUnits D.r w⁻¹, ← MonoidHom.coe_toHomUnits D.r w, map_inv] at hN
        refine Eq.trans ?_ hN
        exact congrArg (fun u : LinearMap.GeneralLinearGroup E V ↦
          (u : Module.End E V) * D.N *
            ((u⁻¹ : LinearMap.GeneralLinearGroup E V) : Module.End E V)) h }
  left_inv D :=
    CrossedWeilDeligneParameter.ext (CrossedCocycle.ext fun w ↦
      (CrossedCocycle.equivMonoidHom_symm_apply _ w).trans
        ((Units.ext (MonoidHom.coe_toHomUnits _ w)).trans
          (CrossedCocycle.equivMonoidHom_apply D.cocycle w))) rfl
  right_inv D := by
    refine WeilDeligneParameter.ext ?_ rfl
    simp only [Equiv.apply_symm_apply]
    exact MonoidHom.ext fun w ↦ MonoidHom.coe_toHomUnits D.r w

section

variable (deg : W →* Multiplicative ℤ) {q : ℕ} (hq : (q : E) ≠ 0)

@[simp]
theorem r_equivWeilDeligneParameter_apply
    (D : CrossedWeilDeligneParameter (1 : Unit →* MulAut (LinearMap.GeneralLinearGroup E V))
      (1 : W →ₜ* Unit) (conjRepresentation E V) {N | IsNilpotent N}
      (WeilDeligneParameter.omega deg hq)) (w : W) :
    (equivWeilDeligneParameter deg hq D).r w = (D.cocycle w : Module.End E V) :=
  congrArg Units.val (CrossedCocycle.equivMonoidHom_apply D.cocycle w)

@[simp]
theorem N_equivWeilDeligneParameter
    (D : CrossedWeilDeligneParameter (1 : Unit →* MulAut (LinearMap.GeneralLinearGroup E V))
      (1 : W →ₜ* Unit) (conjRepresentation E V) {N | IsNilpotent N}
      (WeilDeligneParameter.omega deg hq)) :
    (equivWeilDeligneParameter deg hq D).N = D.monodromy :=
  (rfl)

@[simp]
theorem coe_cocycle_equivWeilDeligneParameter_symm_apply (D : WeilDeligneParameter E W V deg q)
    (w : W) : (((equivWeilDeligneParameter deg hq).symm D).cocycle w : Module.End E V) = D.r w :=
  (congrArg Units.val (CrossedCocycle.equivMonoidHom_symm_apply D.r.toHomUnits w)).trans
    (MonoidHom.coe_toHomUnits D.r w)

@[simp]
theorem monodromy_equivWeilDeligneParameter_symm (D : WeilDeligneParameter E W V deg q) :
    ((equivWeilDeligneParameter deg hq).symm D).monodromy = D.N :=
  (rfl)

end

end GeneralLinear

end CrossedWeilDeligneParameter

end TauCeti
