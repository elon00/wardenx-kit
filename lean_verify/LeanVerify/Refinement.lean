import LeanVerify.Correctness
namespace LeanVerify
def wardenx_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (wardenx_kitMint wardenx_kitInit 2 (2 * wardenx_kitUnitCostWei)).isSome = true := by decide
example : wardenx_kitMint { wardenx_kitInit with locked := 2 } 1 wardenx_kitUnitCostWei = none := by decide
example : wardenx_kitAcceptOwner wardenx_kitInit 0 = none := by decide
end LeanVerify
