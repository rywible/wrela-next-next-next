ifeq ($(origin CC), default)
CC := $(shell command -v clang >/dev/null 2>&1 && echo clang || echo gcc)
endif
CFLAGS := -std=c99 -pedantic -Wall -Wextra -Werror -O2
BUILD_DIR := build
BIN := $(BUILD_DIR)/holw-cleanroom
TEST_BIN := $(BUILD_DIR)/test_cleanroom

.PHONY: all test clean

all: $(BIN)

$(BUILD_DIR):
	@mkdir -p $(BUILD_DIR)

$(BIN): holw_cleanroom.c | $(BUILD_DIR)
	$(CC) $(CFLAGS) -o $(BIN).tmp.$$$$ holw_cleanroom.c && mv -f $(BIN).tmp.$$$$ $(BIN)

$(TEST_BIN): test_cleanroom.c holw_cleanroom.c | $(BUILD_DIR)
	$(CC) $(CFLAGS) -DHOLW_CLEANROOM_TEST_HOOKS -o $(TEST_BIN).tmp.$$$$ test_cleanroom.c && mv -f $(TEST_BIN).tmp.$$$$ $(TEST_BIN)

test: $(BIN) $(TEST_BIN)
	./$(TEST_BIN)

clean:
	rm -rf $(BUILD_DIR)
