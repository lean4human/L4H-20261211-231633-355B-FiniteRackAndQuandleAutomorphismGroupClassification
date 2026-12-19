import Target

open Function

private def Reach {G X : Type} [Group G] (A : G →* Equiv.Perm X) (x y : X) : Prop :=
  ∃ g : G, A g x = y

private theorem reach_refl {G X : Type} [Group G] (A : G →* Equiv.Perm X) (x : X) :
    Reach A x x := ⟨1, by simp⟩

private theorem reach_symm {G X : Type} [Group G] {A : G →* Equiv.Perm X} {x y : X}
    (h : Reach A x y) : Reach A y x := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g⁻¹, by simp only [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]⟩

private theorem reach_trans {G X : Type} [Group G] {A : G →* Equiv.Perm X} {x y z : X}
    (h : Reach A x y) (k : Reach A y z) : Reach A x z := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨a, ha⟩ := k
  exact ⟨a*g, by simpa only [map_mul, Equiv.Perm.mul_apply] using ha⟩

private def Stab {G X : Type} [Group G] (A : G →* Equiv.Perm X) (x : X) : Set G :=
  {g | A g x = x}

private theorem same_stab {G X : Type} [Group G] {A : G →* Equiv.Perm X}
    {x y : X} (h : Stab A x = Stab A y) (g k : G) (hxy : A g x = A k x) :
    A g y = A k y := by
  have hc : k⁻¹*g ∈ Stab A x := by
    change A (k⁻¹*g) x = x
    rw [map_mul, Equiv.Perm.mul_apply, hxy, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [h] at hc
  change A (k⁻¹*g) y = y at hc
  have hd := congrArg (fun u => A k u) hc
  simpa only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left] using hd

private theorem orbit_type {G X : Type} [Group G] (op : X → X → X)
    (A : G →* Equiv.Perm X) (label : X → G)
    (full : ∀ perm : Equiv.Perm X,
      (∀ x y, perm (op x y) = op (perm x) (perm y)) ↔ ∃ g : G, A g = perm)
    (label_spec : ∀ x z, A (label x) z = op z x)
    (label_equiv : ∀ g x, label (A g x) = g * label x * g⁻¹)
    {x y : X} (hst : Stab A x = Stab A y) (hlab : label x = label y) :
    Reach A x y := by
  classical
  by_contra hn
  let f (u : X) : X :=
    if hu : Reach A x u then A (Classical.choose hu) y
    else if hv : Reach A y u then A (Classical.choose hv) x
    else u
  have disjoint {u : X} (hx : Reach A x u) (hy : Reach A y u) : False :=
    hn (reach_trans hx (reach_symm hy))
  have fx (g : G) : f (A g x) = A g y := by
    have hx : Reach A x (A g x) := ⟨g,rfl⟩
    dsimp only [f]
    rw [dite_eq_left hx]
    exact same_stab hst _ _ (Classical.choose_spec hx)
  have fy (g : G) : f (A g y) = A g x := by
    have hy : Reach A y (A g y) := ⟨g,rfl⟩
    have hx : ¬ Reach A x (A g y) := fun h => disjoint h hy
    dsimp only [f]
    rw [dite_eq_right hx, dite_eq_left hy]
    exact same_stab hst.symm _ _ (Classical.choose_spec hy)
  have ff (u : X) : f (f u) = u := by
    by_cases hx : Reach A x u
    · obtain ⟨g,rfl⟩ := hx
      rw [fx,fy]
    · by_cases hy : Reach A y u
      · obtain ⟨g,rfl⟩ := hy
        rw [fy,fx]
      · have e : f u = u := by simp [f,hx,hy]
        rw [e,e]
  have comm (g : G) (u : X) : f (A g u) = A g (f u) := by
    by_cases hx : Reach A x u
    · obtain ⟨k,rfl⟩ := hx
      rw [fx, ← Equiv.Perm.mul_apply, ← map_mul, fx, map_mul, Equiv.Perm.mul_apply]
    · by_cases hy : Reach A y u
      · obtain ⟨k,rfl⟩ := hy
        rw [fy, ← Equiv.Perm.mul_apply, ← map_mul, fy, map_mul, Equiv.Perm.mul_apply]
      · have hx' : ¬ Reach A x (A g u) := fun h =>
          hx (reach_trans h (reach_symm ⟨g,rfl⟩))
        have hy' : ¬ Reach A y (A g u) := fun h =>
          hy (reach_trans h (reach_symm ⟨g,rfl⟩))
        simp [f,hx,hy,hx',hy']
  have preserve (u : X) : label (f u) = label u := by
    by_cases hx : Reach A x u
    · obtain ⟨g,rfl⟩ := hx
      rw [fx,label_equiv,label_equiv,hlab]
    · by_cases hy : Reach A y u
      · obtain ⟨g,rfl⟩ := hy
        rw [fy,label_equiv,label_equiv,hlab]
      · simp [f,hx,hy]
  let p : Equiv.Perm X := { toFun := f, invFun := f, left_inv := ff, right_inv := ff }
  have hp : ∀ a b, p (op a b) = op (p a) (p b) := by
    intro a b
    change f (op a b) = op (f a) (f b)
    rw [← label_spec b a, ← label_spec (f b) (f a), comm, preserve]
  obtain ⟨g,hg⟩ := (full p).mp hp
  have hgx : A g x = y := by
    rw [hg]
    change f x = y
    simpa using fx 1
  exact hn ⟨g,hgx⟩

private theorem cardinal_bound {G X : Type} [Group G] [Finite G] [Finite X]
    (op : X → X → X)
    (bij : ∀ z, Bijective (fun x => op x z))
    (dist : ∀ x y z, op (op x y) z = op (op x z) (op y z))
    (A : G →* Equiv.Perm X) (inj : Injective A)
    (full : ∀ perm : Equiv.Perm X,
      (∀ x y, perm (op x y) = op (perm x) (perm y)) ↔ ∃ g : G, A g = perm) :
    Nat.card X ≤ Nat.card G ^ 3 * 2 ^ Nat.card G := by
  classical
  have hlabel (x : X) : ∃ g : G, A g = Equiv.ofBijective (fun z => op z x) (bij x) := by
    apply (full _).mp
    intro a b
    exact dist a b x
  let label (x : X) : G := Classical.choose (hlabel x)
  have label_spec (x z : X) : A (label x) z = op z x := by
    rw [Classical.choose_spec (hlabel x)]
    rfl
  have label_equiv (g : G) (x : X) : label (A g x) = g * label x * g⁻¹ := by
    apply inj
    ext z
    simp only [map_mul, Equiv.Perm.mul_apply]
    rw [label_spec, label_spec]
    have h := (full (A g)).mpr ⟨g,rfl⟩ (A g⁻¹ z) x
    simpa only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] using h.symm
  let s : Setoid X := ⟨Reach A, reach_refl A, @reach_symm G X _ A, @reach_trans G X _ A⟩
  let rep (x : X) : X := Quotient.out (Quotient.mk s x)
  have rep_reach (x : X) : Reach A (rep x) x  := by
    change s.r (rep x) x
    exact Quotient.exact (Quotient.out_eq (Quotient.mk s x))
  have rep_eq {x y : X} (h : Reach A x y) : rep x = rep y := by
    exact congrArg Quotient.out (Quotient.sound (s := s) h)
  let enc (x : X) : Set G × G × G :=
    (Stab A (rep x), label (rep x), Classical.choose (rep_reach x))
  have hi : Injective enc := by
    intro x y h
    have hs : Stab A (rep x) = Stab A (rep y) := congrArg Prod.fst h
    have hl : label (rep x) = label (rep y) := congrArg (fun a => a.2.1) h
    have hr := orbit_type op A label full label_spec label_equiv hs hl
    have he := rep_eq (reach_trans (reach_symm (rep_reach x)) (reach_trans hr (rep_reach y)))
    have hg : Classical.choose (rep_reach x) = Classical.choose (rep_reach y) :=
      congrArg (fun a => a.2.2) h
    rw [← Classical.choose_spec (rep_reach x), ← Classical.choose_spec (rep_reach y), hg, he]
  have c := Nat.card_le_card_of_injective enc hi
  let _ := Fintype.ofFinite G
  have hset : Nat.card (Set G) = 2 ^ Nat.card G := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_set]
  rw [Nat.card_prod, Nat.card_prod, hset] at c
  have pos : 1 ≤ Nat.card G := Nat.card_pos
  calc
    Nat.card X ≤ 2 ^ Nat.card G * (Nat.card G * Nat.card G) := c
    _ ≤ Nat.card G ^ 3 * 2 ^ Nat.card G := by
      rw [← pow_two, mul_comm]
      gcongr
      norm_num




private theorem bounded {G X : Type} [Group G] [Finite G] [Finite X]
    (op : X → X → X)
    (bij : ∀ z, Bijective (fun x => op x z))
    (dist : ∀ x y z, op (op x y) z = op (op x z) (op y z))
    (A : G →* Equiv.Perm X) (inj : Injective A)
    (full : ∀ perm : Equiv.Perm X,
      (∀ x y, perm (op x y) = op (perm x) (perm y)) ↔ ∃ g : G, A g = perm) :
    ∃ (k : Fin (Nat.card G ^ 3 * 2 ^ Nat.card G + 1))
      (op' : Fin k.val → Fin k.val → Fin k.val),
      (∀ z, Bijective (fun x => op' x z)) ∧
      (∀ x y z, op' (op' x y) z = op' (op' x z) (op' y z)) ∧
      ((∀ x, op x x = x) → (∀ x, op' x x = x)) ∧
      (∃ A' : G →* Equiv.Perm (Fin k.val), Injective A' ∧
        ∀ perm : Equiv.Perm (Fin k.val),
          (∀ x y, perm (op' x y) = op' (perm x) (perm y)) ↔ ∃ g : G, A' g = perm) := by
  classical
  let k : Fin (Nat.card G ^ 3 * 2 ^ Nat.card G + 1) :=
    ⟨Nat.card X, Nat.lt_succ_of_le (cardinal_bound op bij dist A inj full)⟩
  let e : X ≃ Fin k.val := Finite.equivFin X
  let op' (x y : Fin k.val) := e (op (e.symm x) (e.symm y))
  let A' : G →* Equiv.Perm (Fin k.val) := e.permCongrHom.toMonoidHom.comp A
  have he (g : G) (x : X) : A' g (e x) = e (A g x) := by
    change e (A g (e.symm (e x))) = e (A g x)
    rw [e.symm_apply_apply]
  refine ⟨k,op',?_,?_,?_,A',?_,?_⟩
  · intro z
    exact e.bijective.comp ((bij (e.symm z)).comp e.symm.bijective)
  · intro x y z
    simpa only [op', e.symm_apply_apply] using congrArg e (dist (e.symm x) (e.symm y) (e.symm z))
  · intro idem x
    simp [op', idem]
  · exact e.permCongrHom.injective.comp inj
  · intro perm
    let p : Equiv.Perm X := e.symm.permCongr perm
    have hp (x : X) : p x = e.symm (perm (e x)) := rfl
    constructor
    · intro h
      have h' : ∀ x y, p (op x y) = op (p x) (p y) := by
        intro x y
        apply e.injective
        simpa only [hp, e.apply_symm_apply, op', e.symm_apply_apply] using h (e x) (e y)
      obtain ⟨g,hg⟩ := (full p).mp h'
      refine ⟨g,?_⟩
      ext z
      obtain ⟨x,rfl⟩ := e.surjective z
      rw [he, hg,hp,e.apply_symm_apply]
    · rintro ⟨g,rfl⟩ x y
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      simp only [op',e.symm_apply_apply,he]
      rw [(full (A g)).mpr ⟨g,rfl⟩ x y]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  dsimp only
  intro G _ _
  constructor
  · constructor
    · rintro ⟨X,op,hfin,⟨bij,dist⟩,A,inj,full⟩
      let _ := hfin
      obtain ⟨k,op',b,d,_,a,i,f⟩ := bounded op bij dist A inj full
      exact ⟨k,op',⟨b,d⟩,a,i,f⟩
    · rintro ⟨k,op,h,A,i,f⟩
      exact ⟨Fin k.val,op,inferInstance,h,A,i,f⟩
  · constructor
    · rintro ⟨X,op,hfin,⟨⟨bij,dist⟩,idem⟩,A,inj,full⟩
      let _ := hfin
      obtain ⟨k,op',b,d,id',a,i,f⟩ := bounded op bij dist A inj full
      exact ⟨k,op',⟨⟨b,d⟩,id' idem⟩,a,i,f⟩
    · rintro ⟨k,op,h,A,i,f⟩
      exact ⟨Fin k.val,op,inferInstance,h,A,i,f⟩
