import Mathlib

def wishpool_target_prop : Prop :=
  let isRack := fun (X : Type) (op : X → X → X) =>
    (∀ z, Function.Bijective (fun x => op x z)) ∧
      (∀ x y z, op (op x y) z = op (op x z) (op y z))
  let isQuandle := fun (X : Type) (op : X → X → X) =>
    isRack X op ∧ (∀ x, op x x = x)
  ∀ (G : Type) [Group G] [Finite G],
    let order := Nat.card G
    let bound := order ^ 3 * 2 ^ order
    let isFullAutGroup := fun (X : Type) (op : X → X → X) =>
      ∃ action : G →* Equiv.Perm X,
        Function.Injective action ∧
          ∀ perm : Equiv.Perm X,
            (∀ x y, perm (op x y) = op (perm x) (perm y)) ↔
              (∃ g : G, action g = perm)
    let hasRealization := fun (kind : (X : Type) → (X → X → X) → Prop) =>
      ∃ (X : Type) (op : X → X → X), Finite X ∧ kind X op ∧ isFullAutGroup X op
    let passesFiniteTest := fun (kind : (X : Type) → (X → X → X) → Prop) =>
      ∃ (k : Fin (bound + 1)) (op : Fin k.val → Fin k.val → Fin k.val),
        kind (Fin k.val) op ∧ isFullAutGroup (Fin k.val) op
    (hasRealization isRack ↔ passesFiniteTest isRack) ∧
      (hasRealization isQuandle ↔ passesFiniteTest isQuandle)
