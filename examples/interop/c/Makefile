MALLOW ?= $(shell command -v mallow 2>/dev/null || echo $(HOME)/.cache/mallow/mallow)
CC ?= cc
CFLAGS ?= -std=c11 -O2 -Wall -Wextra -Werror
KERNEL := ../kernel/add_bytes.mlw
BUILD := build

.PHONY: all test run clean

all: $(BUILD)/demo

$(BUILD):
	mkdir -p $(BUILD)

# 1. Emit Lean-4-certified ELF64 object directly (works offline: no Lean subprocess needed).
$(BUILD)/add_bytes.o: $(KERNEL) | $(BUILD)
	$(MALLOW) build --deny-unsafe --emit elf -o $@ $<

# 2. Emit C11 header + link-time ABI fingerprint symbols (.rodata).
$(BUILD)/add_bytes.h: $(KERNEL) | $(BUILD)
	$(MALLOW) bindgen --c $< -o $(BUILD)/add_bytes.h --c-abi-asm $(BUILD)/add_bytes_abi.s

$(BUILD)/add_bytes_abi.s: $(BUILD)/add_bytes.h
	@test -f $@

$(BUILD)/add_bytes_abi.o: $(BUILD)/add_bytes_abi.s | $(BUILD)
	$(CC) -c -Wa,--noexecstack $< -o $@

$(BUILD)/main.o: main.c $(BUILD)/add_bytes.h | $(BUILD)
	$(CC) $(CFLAGS) -I$(BUILD) -c main.c -o $@

$(BUILD)/demo: $(BUILD)/main.o $(BUILD)/add_bytes.o $(BUILD)/add_bytes_abi.o
	$(CC) $(CFLAGS) $^ -o $@

run: $(BUILD)/demo
	./$(BUILD)/demo

test: $(BUILD)/demo
	./$(BUILD)/demo

clean:
	rm -rf $(BUILD)
