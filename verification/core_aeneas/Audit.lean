import Proofs

-- Layer 1 decision & envelope proofs (Decisions.lean)
#print axioms CoreAudit.inferenceDecisions
#print axioms CoreAudit.vmDecisions
#print axioms CoreAudit.chargeBulk
#print axioms CoreAudit.dirtyTotal
#print axioms CoreAudit.registrationDecisions
#print axioms CoreAudit.appendEnvelope
#print axioms CoreAudit.envelopeInjective

-- HOL-W kernel, canonical serialization, and model soundness (HolKernelProofs.lean)
#print axioms CoreAudit.holKernelAudit
#print axioms CoreAudit.witnessedSubtype
#print axioms CoreAudit.encodeFromNodesTotal
#print axioms CoreAudit.readCountSpec
#print axioms CoreAudit.holKernelSoundness
#print axioms CoreAudit.holKernelConsistent

-- DetVm execution, ALU correspondence, and dirty-page zero isolation (DetVmBridgeProofs.lean)
#print axioms CoreAudit.detVmBridgeAudit
#print axioms CoreAudit.signedBoundary
#print axioms CoreAudit.blockAluCorrespondence
#print axioms CoreAudit.symbolicAluCorrespondence
#print axioms CoreAudit.writeBytesPreservesDirty
#print axioms CoreAudit.prepareMemoryZeroIsolation

-- Registration, WCHK envelope, switch gate, and FIPS 180-4 SHA-256 (RegistrationCryptoProofs.lean)
#print axioms CoreAudit.wchkExactAcceptance
#print axioms CoreAudit.rolloutArithmetic
#print axioms CoreAudit.packChecked
#print axioms CoreAudit.sha256Total
#print axioms CoreAudit.sha256CompressFips180_4
#print axioms CoreAudit.fromHexBytesSpec
#print axioms CoreAudit.exactPackWchkInputSpec
#print axioms CoreAudit.decodeNatNumeralSpec
#print axioms CoreAudit.canonNatUniqueVal
#print axioms CoreAudit.verifySwitchArgsSpec
#print axioms CoreAudit.checkerChainSoundness
