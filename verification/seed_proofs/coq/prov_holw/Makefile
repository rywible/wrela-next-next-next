# Stage 4 PR-51 Shard 5: Coq 8.20.1 proof of 14-clause Prov_HOLW soundness & encode_pkg injectivity
COQC ?= coqc
COQFLAGS := -Q . ProvHolw
TIMEOUT ?= timeout 90

VFILES := Syntax.v Typing.v Encode.v Derivable.v Semantics.v Soundness.v ProvHolw.v
VOFILES := $(VFILES:.v=.vo)

.PHONY: all clean verify

all: $(VOFILES)

Syntax.vo: Syntax.v
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

Typing.vo: Typing.v Syntax.vo
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

Encode.vo: Encode.v Syntax.vo Typing.vo
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

Derivable.vo: Derivable.v Syntax.vo Typing.vo Encode.vo
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

Semantics.vo: Semantics.v Syntax.vo Typing.vo
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

Soundness.vo: Soundness.v Syntax.vo Typing.vo Encode.vo Derivable.vo Semantics.vo
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

ProvHolw.vo: ProvHolw.v Syntax.vo Typing.vo Encode.vo Derivable.vo Semantics.vo Soundness.vo
	$(TIMEOUT) $(COQC) $(COQFLAGS) $<

verify:
	./verify_prov_holw.sh

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux .lia.cache .nia.cache CoqMakefile CoqMakefile.conf
