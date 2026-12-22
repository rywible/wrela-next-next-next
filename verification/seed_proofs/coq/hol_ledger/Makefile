# Makefile for Stage 4 PR-51 Shard 7:
# Coq/CompCert Clight verification of frozen core/seed/{hol,ledger}.c
# Builds in parallel with `make -j 4`; every coqc invocation is bounded by timeout 90.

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
	-R . WrelaHolLedger

VFILES := \
	hol_clight.v \
	ledger_clight.v \
	HolModel.v \
	HolSoundness.v \
	LedgerSoundness.v \
	ClightBridge.v

VOFILES := $(VFILES:.v=.vo)

.PHONY: all clean check

all: $(VOFILES)

hol_clight.vo: hol_clight.v
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

ledger_clight.vo: ledger_clight.v
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

HolModel.vo: HolModel.v
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

HolSoundness.vo: HolSoundness.v HolModel.vo
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

LedgerSoundness.vo: LedgerSoundness.v HolModel.vo HolSoundness.vo
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

ClightBridge.vo: ClightBridge.v hol_clight.vo ledger_clight.vo HolModel.vo HolSoundness.vo LedgerSoundness.vo
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

check:
	./verify_hol_ledger.sh

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux .lia.cache .nia.cache
