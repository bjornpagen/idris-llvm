// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Runtime C ABI function declarations shared by lowered code and runtime/.
#ifndef IDRIS_RT_OPS_H
#define IDRIS_RT_OPS_H

// idr.f64.to_int
int64_t idris_rt_to_int(double value);
// idr.big.add
idris_rt_big idris_rt_big_add(idris_rt_big lhs, idris_rt_big rhs);
// idr.big.mul
idris_rt_big idris_rt_big_mul(idris_rt_big lhs, idris_rt_big rhs);
// idr.big.sub
idris_rt_big idris_rt_big_sub(idris_rt_big lhs, idris_rt_big rhs);
// idr.big.and
idris_rt_big idris_rt_big_and(idris_rt_big lhs, idris_rt_big rhs);
// idr.big.or
idris_rt_big idris_rt_big_or(idris_rt_big lhs, idris_rt_big rhs);
// idr.big.xor
idris_rt_big idris_rt_big_xor(idris_rt_big lhs, idris_rt_big rhs);
// idr.big.shl
idris_rt_big idris_rt_big_shl(idris_rt_big lhs, idris_rt_big rhs);
// idr.big.shr
idris_rt_big idris_rt_big_shr(idris_rt_big lhs, idris_rt_big rhs);
// idr.big.div
idris_rt_big idris_rt_big_div(idris_rt_big lhs, idris_rt_big rhs);
// idr.big.mod
idris_rt_big idris_rt_big_mod(idris_rt_big lhs, idris_rt_big rhs);
// idr.big.neg
idris_rt_big idris_rt_big_neg(idris_rt_big value);
// idr.nat.pred
idris_rt_big idris_rt_big_pred(idris_rt_big value);
// idr.big.cmp
int32_t idris_rt_big_cmp(idris_rt_big lhs, idris_rt_big rhs);
// idr.nat.from_big
idris_rt_big idris_rt_nat_from_big(idris_rt_big value);
// idr.big.from_sint
idris_rt_big idris_rt_big_from_int_s(int64_t value);
// idr.big.from_uint
idris_rt_big idris_rt_big_from_int_u(uint64_t value);
// idr.big.small
idris_rt_big idris_rt_small_word(int64_t value);
// idr.big.to_int
int64_t idris_rt_big_to_int(idris_rt_big value);
// idr.big.from_double
idris_rt_big idris_rt_big_from_double(double value);
// idr.big.to_double
double idris_rt_big_to_double(idris_rt_big value);
// idr.big.from_str
idris_rt_big idris_rt_big_from_str(const idris_rt_str *str);
// idr.str.substr
const idris_rt_str * idris_rt_str_substr(const idris_rt_str *str, int64_t start, int64_t length);
// idr.str.reverse
const idris_rt_str * idris_rt_str_reverse(const idris_rt_str *str);
// idr.str.drop_bytes
const idris_rt_str * idris_rt_str_drop_bytes(const idris_rt_str *str, int64_t offset);
// idr.str.tail
const idris_rt_str * idris_rt_str_tail(const idris_rt_str *str);
// idr.str.length
int64_t idris_rt_str_length(const idris_rt_str *str);
// idr.str.bytes_length
int64_t idris_rt_str_bytes_length(const idris_rt_str *str);
// idr.str.scalar_at
int32_t idris_rt_str_scalar_at(const idris_rt_str *str, int64_t offset);
// idr.str.scalar_bytes
int64_t idris_rt_str_scalar_bytes(int32_t value);
// idr.str.index
int32_t idris_rt_str_index(const idris_rt_str *str, int64_t index);
// idr.str.head
int32_t idris_rt_str_head(const idris_rt_str *str);
// idr.str.cmp
int32_t idris_rt_str_cmp(const idris_rt_str *lhs, const idris_rt_str *rhs);
// idr.str.to_int
int64_t idris_rt_str_to_int(const idris_rt_str *str);
// idr.str.to_double
double idris_rt_str_to_double(const idris_rt_str *str);
// idr.io.get_byte
int32_t idris_rt_io_get_byte(void);
// idr.io.get_line
const idris_rt_str * idris_rt_io_get_line(void);
// idr.io.write_bytes
int64_t idris_rt_io_write_bytes(int64_t handle, idris_rt_array *buffer, int64_t offset, int64_t count);
// idr.io.read_bytes
int64_t idris_rt_io_read_bytes(int64_t handle, idris_rt_array *buffer, int64_t offset, int64_t count);
// idr.io.eof
int64_t idris_rt_io_eof(int64_t handle);
// idr.io.n_processors
int64_t idris_rt_io_n_processors(void);
// idr.io.exit
IDRIS_RT_NORETURN void idris_rt_exit(uint8_t status);
// idr.buffer.copy
void idris_rt_io_buffer_copy(idris_rt_array *src, int64_t src_offset, int64_t len, idris_rt_array *dst, int64_t dst_offset);
// idr.buffer.set_string
void idris_rt_io_buffer_set_string(idris_rt_array *buffer, int64_t offset, const idris_rt_str *str);
// idr.buffer.get_string
const idris_rt_str * idris_rt_io_buffer_get_string(idris_rt_array *buffer, int64_t offset, int64_t len);
// idr.io.file_open
int64_t idris_rt_io_file_open(const idris_rt_str *path, const idris_rt_str *mode);
// idr.io.file_close
void idris_rt_io_file_close(int64_t file);
int64_t idris_rt_io_pipe_open(const idris_rt_str *command, const idris_rt_str *mode);
int64_t idris_rt_io_pipe_close(int64_t file);
// idr.io.file_error
int64_t idris_rt_io_file_error(int64_t handle);
// idr.io.file_errno
int64_t idris_rt_io_file_errno(void);
// idr.io.file_read_line
int64_t idris_rt_io_file_read_line(int64_t handle);
// idr.io.file_read_chars
int64_t idris_rt_io_file_read_chars(int64_t max, int64_t file);
// idr.io.file_read_char
int64_t idris_rt_io_file_read_char(int64_t handle);
// idr.io.file_write_line
int64_t idris_rt_io_file_write_line(int64_t file, const idris_rt_str *line);
// idr.io.file_flush
int64_t idris_rt_io_file_flush(int64_t handle);
// idr.io.file_seek_line
int64_t idris_rt_io_file_seek_line(int64_t handle);
// idr.io.file_remove
int64_t idris_rt_io_file_remove(const idris_rt_str *path);
// idr.io.file_size
int64_t idris_rt_io_file_size(int64_t handle);
// idr.io.file_poll
int64_t idris_rt_io_file_poll(int64_t handle);
// idr.io.file_is_tty
int64_t idris_rt_io_file_is_tty(int64_t handle);
// idr.io.file_time
int64_t idris_rt_io_file_time(int64_t file);
// idr.handle.file_time
int64_t idris_rt_handle_file_time_atime_sec(int64_t times);
// idr.handle.file_time
int64_t idris_rt_handle_file_time_atime_nsec(int64_t times);
// idr.handle.file_time
int64_t idris_rt_handle_file_time_mtime_sec(int64_t times);
// idr.handle.file_time
int64_t idris_rt_handle_file_time_mtime_nsec(int64_t times);
// idr.handle.file_time
int64_t idris_rt_handle_file_time_ctime_sec(int64_t times);
// idr.handle.file_time
int64_t idris_rt_handle_file_time_ctime_nsec(int64_t times);
// idr.io.file_chmod
int64_t idris_rt_io_file_chmod(const idris_rt_str *path, int64_t mode);
// idr.io.dir_current
int64_t idris_rt_io_dir_current(void);
// idr.io.dir_change
int64_t idris_rt_io_dir_change(const idris_rt_str *path);
// idr.io.dir_create
int64_t idris_rt_io_dir_create(const idris_rt_str *path);
// idr.io.dir_remove
void idris_rt_io_dir_remove(const idris_rt_str *path);
// idr.io.dir_open
int64_t idris_rt_io_dir_open(const idris_rt_str *path);
// idr.io.dir_close
void idris_rt_io_dir_close(int64_t dir);
// idr.io.dir_entry
int64_t idris_rt_io_dir_entry(int64_t handle);
// idr.io.arg_count
int64_t idris_rt_io_arg_count(void);
// idr.io.arg
const idris_rt_str * idris_rt_io_arg(int64_t index);
// idr.io.env_get
int64_t idris_rt_io_env_get(const idris_rt_str *name);
// idr.io.env_pair
int64_t idris_rt_io_env_pair(int64_t index);
// idr.io.env_set
int64_t idris_rt_io_env_set(const idris_rt_str *name, const idris_rt_str *value, int64_t overwrite);
// idr.io.env_unset
int64_t idris_rt_io_env_unset(const idris_rt_str *name);
// idr.io.sleep
void idris_rt_io_sleep(int64_t seconds);
// idr.io.usleep
void idris_rt_io_usleep(int64_t microseconds);
// idr.io.time
int64_t idris_rt_io_time(void);
// idr.io.pid
int64_t idris_rt_io_pid(void);
// idr.io.term_raw
int64_t idris_rt_io_term_raw(void);
// idr.io.term_reset
void idris_rt_io_term_reset(void);
// idr.io.term_cols
int64_t idris_rt_io_term_cols(void);
// idr.io.term_lines
int64_t idris_rt_io_term_lines(void);
// idr.io.errno
int64_t idris_rt_io_errno(void);
// idr.str.of_errno
const idris_rt_str * idris_rt_io_strerror(int64_t code);
// idr.io.clock
int64_t idris_rt_io_clock_monotonic(void);
// idr.io.clock
int64_t idris_rt_io_clock_utc(void);
// idr.io.clock
int64_t idris_rt_io_clock_process(void);
// idr.io.clock
int64_t idris_rt_io_clock_thread(void);
// idr.handle.string
const idris_rt_str * idris_rt_handle_string(int64_t handle);
// idr.io.handle_free
void idris_rt_io_handle_free(int64_t handle);

// a new block of size bytes for a counted cell, an array's as every other's, whose header and fields its caller writes before anything reads it
IDRIS_RT_FRESH idris_rt_header * idris_rt_cell(int64_t size);
// memref.copy of one view onto another that no memcpy covers, of elements of stride bytes that hold no reference, nothing counted
void idris_rt_memref_copy(int64_t rank, int32_t stride, const idris_rt_memref *from, const idris_rt_memref *to);
// one more owned reference to a word of its kind
void idris_rt_inc_cell(idris_rt_header *word);
// one more owned reference to a word of its kind
void idris_rt_inc_maybe_cell(idris_rt_header *word);
// one more owned reference to a word of its kind
void idris_rt_inc_big(idris_rt_big word);
// one owned reference less to a word of its kind: true when it was the last, the cell then dead and nothing it holds released
bool idris_rt_last_cell(idris_rt_header *word);
// one owned reference less to a word of its kind: true when it was the last, the cell then dead and nothing it holds released
bool idris_rt_last_maybe_cell(idris_rt_header *word);
// one owned reference less to a word of its kind: true when it was the last, the cell then dead and nothing it holds released
bool idris_rt_last_big(idris_rt_big word);
// whether a counted cell holds the only reference to itself: its count is 1
bool idris_rt_is_unique(const idris_rt_header *cell);
// one reference less to a cell found shared, never its last
void idris_rt_unshare(idris_rt_header *cell);
// frees the memory of a dead cell: a reuse token proved exclusive whose fields were moved out, or a cell its type's release has released
void idris_rt_free_token(idris_rt_header *cell);
// frees the memory of a dead cell whose allocated byte size is statically known
void idris_rt_free_sized(idris_rt_header *cell, int64_t size);
// frees the memory of a reuse token that may be null, whose fields were moved out
void idris_rt_free_maybe_token(idris_rt_header *cell);
// a dead cell on top of a dying list whose top was top, null for an empty list: the new top, the link in the cell's count and its info word's upper half
idris_rt_header * idris_rt_dying_push(idris_rt_header *cell, idris_rt_header *top);
// the cell below a dying list's top, null at its end: the link read out of the top and cleared
idris_rt_header * idris_rt_dying_next(idris_rt_header *cell);
// whether a handle holds a string, the program's or the runtime's: what check.holds_string asks
bool idris_rt_handle_holds_string(int64_t handle);
// a new string of bytes bytes and scalars scalar values, to be written in place
idris_rt_str * idris_rt_str_alloc(int64_t bytes, int64_t scalars);
// a character's UTF-8 written into a string being built, giving the next offset
int64_t idris_rt_str_put_char(idris_rt_str *s, int64_t offset, int32_t c);
// a string's bytes written into a string being built, giving the next offset
int64_t idris_rt_str_put_str(idris_rt_str *s, int64_t offset, const idris_rt_str *part);
// a string's UTF-8 written to standard output
void idris_rt_io_put_str(const idris_rt_str *str);
// a character's UTF-8 written to standard output
void idris_rt_io_put_char(int32_t ch);
// a builder's cell grown to hold bytes bytes of text, its text so far kept, its room where its byte count will be
idris_rt_str * idris_rt_str_grow(idris_rt_str *s, int64_t bytes);
// the string a builder built, its header written; the empty string where it wrote nothing
const idris_rt_str * idris_rt_str_freeze(idris_rt_str *s, int64_t bytes, int64_t scalars);
// the bytes of the decimal text of a signed integer
int64_t idris_rt_text_bytes_s(int64_t value);
// the decimal text of a signed integer written into a string being built, giving the next offset
int64_t idris_rt_str_put_s(idris_rt_str *s, int64_t offset, int64_t value);
// the decimal text of a signed integer written to standard output
void idris_rt_io_put_s(int64_t value);
// the bytes of the decimal text of an unsigned integer
int64_t idris_rt_text_bytes_u(uint64_t value);
// the decimal text of an unsigned integer written into a string being built, giving the next offset
int64_t idris_rt_str_put_u(idris_rt_str *s, int64_t offset, uint64_t value);
// the decimal text of an unsigned integer written to standard output
void idris_rt_io_put_u(uint64_t value);
// the bytes of the decimal text of a Double
int64_t idris_rt_text_bytes_f64(double value);
// the decimal text of a Double written into a string being built, giving the next offset
int64_t idris_rt_str_put_f64(idris_rt_str *s, int64_t offset, double value);
// the decimal text of a Double written to standard output
void idris_rt_io_put_f64(double value);
// the bytes of the decimal text of an Integer
int64_t idris_rt_text_bytes_big(idris_rt_big value);
// the decimal text of an Integer written into a string being built, giving the next offset
int64_t idris_rt_str_put_big(idris_rt_str *s, int64_t offset, idris_rt_big value);
// the decimal text of an Integer written to standard output
void idris_rt_io_put_big(idris_rt_big value);
// ends the program as a crash of a cause of the closed set, at its site
IDRIS_RT_NORETURN __attribute__((cold)) void idris_rt_crash_at(int32_t cause, const idris_rt_text *function, const idris_rt_text *place);
// ends the program as a crash of a cause whose line reads the operand its guard found false, at its site
IDRIS_RT_NORETURN __attribute__((cold)) void idris_rt_crash_operand_at(int32_t cause, int64_t operand, const idris_rt_text *function, const idris_rt_text *place);
// ends the program as a crash of the text a trusted library gave idris_crash, at its site
IDRIS_RT_NORETURN __attribute__((cold)) void idris_rt_crash_message_at(const idris_rt_str *message, const idris_rt_text *function, const idris_rt_text *place);
// ends the program as out of memory, for a size no allocation can meet
IDRIS_RT_NORETURN __attribute__((cold)) void idris_rt_out_of_memory(void);
// a chunk of at least size_hint bytes, or null for a hint of 0
char * idris_rt_arena_open(int64_t size_hint);
// releases a chunk opened by idris_rt_arena_open; null does nothing
void idris_rt_arena_close(char *cursor);
// the next frame's bytes on the thread's frame stack, contiguous within a chunk: the frame's first byte
char * idris_rt_frame_push(int64_t bytes);
// where the thread's frame stack's top frame ends, its tag the bytes just below
char * idris_rt_frame_top(void);
// the top frame's bytes given back, a chunk it empties kept as the one spare
void idris_rt_frame_pop(int64_t bytes);
// the entry of a program that links the runtime every shipped program links, which main calls with the program's static facts
IDRIS_RT_NORETURN void idris_rt_start(const idris_rt_program *program, int32_t argc, char * *argv);
// the entry of a program that links the checked runtime, which main calls with the program's static facts and the release of its program-level cells
IDRIS_RT_NORETURN void idris_rt_start_checked(const idris_rt_checked_program *program, int32_t argc, char * *argv);

#endif // IDRIS_RT_OPS_H
