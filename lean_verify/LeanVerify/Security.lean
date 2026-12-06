import LeanVerify.Invariants
namespace LeanVerify
theorem wardenx_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : wardenx_kitMint st amt val = none := by
  simp [wardenx_kitMint, hLock]

theorem wardenx_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * wardenx_kitUnitCostWei) : wardenx_kitMint st amt val = none := by
  unfold wardenx_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem wardenx_kit_zero_owner_rejected (st : ContractState) :
    wardenx_kitAcceptOwner st 0 = none := by
  simp [wardenx_kitAcceptOwner]
end LeanVerify
