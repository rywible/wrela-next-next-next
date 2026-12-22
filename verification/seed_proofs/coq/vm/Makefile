# Wrela Stage 4 PR-51 Shard 3: Coq/CompCert Clight verification of core/seed/vm.c
# Offline audit only (never invoked by Cargo or daily workspace tests).

COMPCERT_DIR ?= $(HOME)/.cache/wrela-tools/CompCert
REPO_ROOT ?= ../../../..
CLIGHTGEN ?= clightgen
COQC ?= timeout 90 coqc

COQFLAGS := \
	-R $(COMPCERT_DIR)/lib compcert.lib \
	-R $(COMPCERT_DIR)/common compcert.common \
	-R $(COMPCERT_DIR)/x86_64 compcert.x86_64 \
	-R $(COMPCERT_DIR)/x86 compcert.x86 \
	-R $(COMPCERT_DIR)/backend compcert.backend \
	-R $(COMPCERT_DIR)/cfrontend compcert.cfrontend \
	-R $(COMPCERT_DIR)/driver compcert.driver \
	-R $(COMPCERT_DIR)/cparser compcert.cparser \
	-R $(COMPCERT_DIR)/export compcert.export \
	-R $(COMPCERT_DIR)/flocq Flocq \
	-R $(COMPCERT_DIR)/MenhirLib MenhirLib \
	-R . WrelaVm

VFILES := \
	vm_clight.v \
	VmSpec.v \
	VmClightMem.v \
	VmClightHelpers.v \
	VmClightStep.v \
	VmClightStep2.v \
	VmClightProof.v

VOFILES := $(VFILES:.v=.vo)

.PHONY: all verify clightgen-check clean

all: $(VOFILES)

vm_clight.vo: vm_clight.v
	$(COQC) $(COQFLAGS) $<

VmSpec.vo: VmSpec.v
	$(COQC) $(COQFLAGS) $<

VmClightMem.vo: VmClightMem.v VmSpec.vo vm_clight.vo
	$(COQC) $(COQFLAGS) $<

VmClightHelpers.vo: VmClightHelpers.v VmSpec.vo vm_clight.vo VmClightMem.vo
	$(COQC) $(COQFLAGS) $<

VmClightStep.vo: VmClightStep.v VmSpec.vo vm_clight.vo VmClightMem.vo VmClightHelpers.vo
	$(COQC) $(COQFLAGS) $<

VmClightStep2.vo: VmClightStep2.v VmSpec.vo vm_clight.vo VmClightMem.vo VmClightHelpers.vo VmClightStep.vo
	$(COQC) $(COQFLAGS) $<

VmClightProof.vo: VmClightProof.v VmSpec.vo vm_clight.vo VmClightMem.vo VmClightHelpers.vo VmClightStep.vo VmClightStep2.vo
	$(COQC) $(COQFLAGS) $<

clightgen-check:
	@tmp=$$(mktemp --suffix=.v); \
	trap 'rm -f "$$tmp"' EXIT; \
	(cd "$(REPO_ROOT)" && $(CLIGHTGEN) -normalize -std=c99 -o "$$tmp" core/seed/vm.c); \
	diff -u vm_clight.v "$$tmp"

verify:
	./verify_vm.sh

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux *.lia.cache *.nia.cache
