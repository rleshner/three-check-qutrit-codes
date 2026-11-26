import FiveQutritCodes.Finite
import FiveQutritCodes.Pure

namespace FiveQutritCodes.Shared

open Site

def decode (n : Nat) : Wedge :=
  ⟨⟨Finite.x n % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨Finite.y n, Nat.mod_lt _ (by decide)⟩,
   ⟨Finite.z n, Nat.mod_lt _ (by decide)⟩⟩

def wedgeRep (i : Fin 7) : List Wedge :=
  (Finite.representatives[i.val]'(i.isLt)).map decode

def pureRep (i : Fin 7) := (wedgeRep i).map canonical

end FiveQutritCodes.Shared
