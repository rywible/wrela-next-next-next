CC ?= cc
CFLAGS ?= -std=c99 -pedantic -Wall -Wextra -Werror -O2
SRCS := hol.c vm.c ledger.c hash.c main.c
HDRS := core.h hash.h
BIN := build/holw-seed

.PHONY: all clean test

all: $(BIN)

$(BIN): $(SRCS) $(HDRS)
	@mkdir -p build
	$(CC) $(CFLAGS) -o build/holw-seed.tmp.$$$$ $(SRCS) && mv -f build/holw-seed.tmp.$$$$ $(BIN)

test: $(BIN)
	@mkdir -p build
	$(CC) $(CFLAGS) -DWRELA_TEST_CUSTOM_PIN -o build/test_seed.tmp.$$$$ tests/test_seed.c hol.c vm.c ledger.c hash.c && mv -f build/test_seed.tmp.$$$$ build/test_seed
	$(CC) $(CFLAGS) -DWRELA_TEST_WEAK_HASH -DWRELA_TEST_CUSTOM_PIN -o build/test_seed_weak.tmp.$$$$ tests/test_seed_weak.c hol.c vm.c ledger.c hash.c && mv -f build/test_seed_weak.tmp.$$$$ build/test_seed_weak
	./build/test_seed
	./build/test_seed_weak

clean:
	rm -rf build
