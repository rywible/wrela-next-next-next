# Makefile for Coq/CompCert Clight verification of core/seed/hash.c
# Builds in parallel with `make -j 6`; every coqc invocation is bounded by timeout 90.

CC_DIR ?= $(HOME)/.cache/wrela-tools/CompCert
COQC ?= coqc
TIMEOUT ?= timeout 90

COQFLAGS := \
	-R $(CC_DIR)/lib compcert.lib \
	-R $(CC_DIR)/common compcert.common \
	-R $(CC_DIR)/x86_64 compcert.x86_64 \
	-R $(CC_DIR)/x86 compcert.x86 \
	-R $(CC_DIR)/backend compcert.backend \
	-R $(CC_DIR)/cfrontend compcert.cfrontend \
	-R $(CC_DIR)/driver compcert.driver \
	-R $(CC_DIR)/cparser compcert.cparser \
	-R $(CC_DIR)/export compcert.export \
	-R $(CC_DIR)/flocq Flocq \
	-R $(CC_DIR)/MenhirLib MenhirLib \
	-R . WrelaHash

VFILES := \
	ByteOps.v \
	Sha512Spec.v \
	Sha3Spec.v \
	HashV2Spec.v \
	hash_clight.v \
	ClightMem.v \
	ClightUtil.v \
	Sha512Clight.v \
	Sha3Clight.v \
	HashClightProof.v

VOFILES := $(VFILES:.v=.vo)

.PHONY: all clean

all: $(VOFILES)

%.vo: %.v
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

Sha512Spec.vo: ByteOps.vo
Sha3Spec.vo: ByteOps.vo
HashV2Spec.vo: ByteOps.vo Sha512Spec.vo Sha3Spec.vo
ClightMem.vo: ByteOps.vo Sha512Spec.vo Sha3Spec.vo HashV2Spec.vo hash_clight.vo
ClightUtil.vo: ByteOps.vo Sha512Spec.vo Sha3Spec.vo HashV2Spec.vo hash_clight.vo ClightMem.vo
Sha512Clight.vo: ByteOps.vo Sha512Spec.vo Sha3Spec.vo HashV2Spec.vo hash_clight.vo ClightMem.vo ClightUtil.vo
Sha3Clight.vo: ByteOps.vo Sha512Spec.vo Sha3Spec.vo HashV2Spec.vo hash_clight.vo ClightMem.vo ClightUtil.vo
HashClightProof.vo: ByteOps.vo Sha512Spec.vo Sha3Spec.vo HashV2Spec.vo hash_clight.vo ClightMem.vo ClightUtil.vo Sha512Clight.vo Sha3Clight.vo

clean:
	rm -f *.vo *.vos *.vok *.glob .*.aux .lia.cache
