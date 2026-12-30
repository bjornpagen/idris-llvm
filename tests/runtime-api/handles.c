// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* Every handle entry point across -1, stdin/out/err, open file, closed file, and directory. */
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#include "checked.h"
#include "program.h"

static const char content[] = "Ab\ncd\nef\ngh\n";
static char directory[] = "/tmp/idris-rt-handles.XXXXXX";
static char path[sizeof directory + 16];

static const char *in(const char *name) {
  snprintf(path, sizeof path, "%s/%s", directory, name);
  return path;
}
static const idris_rt_str *text(const char *s) { return idris_rt_str_from_utf8(s, strlen(s)); }
static int isNullHandle(int64_t handle) { return handle == -1; }

static void say(const char *format, ...) {
  char line[1024];
  va_list arguments;
  va_start(arguments, format);
  int n = vsnprintf(line, sizeof line, format, arguments);
  va_end(arguments);
  const idris_rt_str *s = idris_rt_str_from_utf8(line, (size_t)n);
  idris_rt_io_put_str(s);
  prop_drop_cell(s);
}

static void resetErrno(void) {
  const idris_rt_str *none = text(in("none"));
  idris_rt_io_file_remove(none);
  prop_drop_cell(none);
}

static const char *errnoLeft(char *room, size_t size) {
  int64_t e = idris_rt_io_errno();
  if (e == ENOENT) return "";
  if (e == EBADF) return " EBADF";
  snprintf(room, size, " errno %lld", (long long)e);
  return room;
}

enum { HANDLES = 7 };
static const char *const names[HANDLES] = {"-1", "0", "1", "2", "file", "closed", "directory"};
typedef struct { int64_t at[HANDLES]; } Handles;

static void stringResult(int64_t handle, char *out, size_t size) {
  if (isNullHandle(handle)) { snprintf(out, size, "null"); return; }
  const idris_rt_str *s = idris_rt_handle_string(handle);
  const char *bytes = idris_rt_str_bytes(s);
  size_t at = (size_t)snprintf(out, size, "\"");
  for (uint64_t i = 0; i < s->bytes && at + 3 < size; ++i)
    at += (size_t)(bytes[i] == '\n' ? snprintf(out + at, size - at, "\\n")
                                    : snprintf(out + at, size - at, "%c", bytes[i]));
  snprintf(out + at, size - at, "\"");
  prop_drop_cell(s);
  idris_rt_io_handle_free(handle);
}

typedef void (*Call)(int64_t handle, char *out, size_t size);
static void row(const char *entry, const Handles *handles, Call call) {
  char line[1024];
  size_t at = (size_t)snprintf(line, sizeof line, "%s:", entry);
  for (int i = 0; i < HANDLES; ++i) {
    char result[256], room[32];
    resetErrno();
    call(handles->at[i], result, sizeof result);
    at += (size_t)snprintf(line + at, sizeof line - at, "%s %s %s%s", i == 0 ? "" : ",", names[i],
                           result, errnoLeft(room, sizeof room));
  }
  say("%s\n", line);
}

static idris_rt_array *buffer;

#define NUM_OP(NAME, EXPR) static void NAME(int64_t h, char *o, size_t n) { snprintf(o, n, "%lld", (long long)(EXPR)); }
#define STR_OP(NAME, EXPR) static void NAME(int64_t h, char *o, size_t n) { stringResult((EXPR), o, n); }

NUM_OP(readChar, idris_rt_io_file_read_char(h))
STR_OP(readLine, idris_rt_io_file_read_line(h))
STR_OP(readChars2, idris_rt_io_file_read_chars(2, h))
STR_OP(readChars0, idris_rt_io_file_read_chars(0, h))
NUM_OP(seekLine, idris_rt_io_file_seek_line(h))
NUM_OP(endOfFile, idris_rt_io_eof(h))
NUM_OP(fileError, idris_rt_io_file_error(h))
NUM_OP(filePoll, idris_rt_io_file_poll(h))
NUM_OP(isTty, idris_rt_io_file_is_tty(h))
NUM_OP(fileFlush, idris_rt_io_file_flush(h))

static void readBytes8(int64_t h, char *o, size_t n) {
  memset(idris_rt_array_bytes(buffer), '.', 16);
  int64_t got = idris_rt_io_read_bytes(h, buffer, 4, 8);
  char seen[17];
  for (int i = 0; i < 16; ++i)
    seen[i] = idris_rt_array_bytes(buffer)[i] == '\n' ? '/' : idris_rt_array_bytes(buffer)[i];
  seen[16] = '\0';
  snprintf(o, n, "%lld [%s]", (long long)got, seen);
}

static void fileSize(int64_t h, char *o, size_t n) {
  int64_t bytes = idris_rt_io_file_size(h);
  if (bytes >= 0 && (h == 1 || h == 2)) snprintf(o, n, "a size");
  else snprintf(o, n, "%lld", (long long)bytes);
}

static int64_t (*const timeFields[6])(int64_t) = {
    idris_rt_handle_file_time_atime_sec, idris_rt_handle_file_time_atime_nsec,
    idris_rt_handle_file_time_mtime_sec, idris_rt_handle_file_time_mtime_nsec,
    idris_rt_handle_file_time_ctime_sec, idris_rt_handle_file_time_ctime_nsec};

static void fileTime(int64_t h, char *o, size_t n) {
  int64_t times = idris_rt_io_file_time(h);
  size_t at = 0;
  for (int i = 0; i < 6; ++i) {
    int64_t v = timeFields[i](times);
    int valid = i % 2 == 0 ? v > 0 : v >= 0 && v < 1000000000;
    at += (size_t)snprintf(o + at, n - at, "%s%s", i == 0 ? "" : "/", valid ? "t" : v == -1 ? "-1" : "?");
  }
  idris_rt_io_handle_free(times);
}

static void dirEntry(int64_t h, char *o, size_t n) {
  snprintf(o, n, "%s", isNullHandle(idris_rt_io_dir_entry(h)) ? "null" : "a name");
}

static void writeLineWith(const char *txt, int64_t h, char *o, size_t n) {
  const idris_rt_str *line = text(txt);
  snprintf(o, n, "%lld", (long long)idris_rt_io_file_write_line(h, line));
  prop_drop_cell(line);
}
static void writeLine(int64_t h, char *o, size_t n) { writeLineWith("written by write_line\n", h, o, n); }
static void writeEmptyLine(int64_t h, char *o, size_t n) { writeLineWith("", h, o, n); }

static void writeBytes4(int64_t h, char *o, size_t n) {
  memcpy(idris_rt_array_bytes(buffer), "..wb\n..", 7);
  snprintf(o, n, "%lld", (long long)idris_rt_io_write_bytes(h, buffer, 2, 3));
}

static void closing(void (*entry)(int64_t), int64_t h, char *o, size_t n) {
  entry(h);
  char room[32], left[32];
  snprintf(left, sizeof left, "%s", errnoLeft(room, sizeof room));
  resetErrno();
  (void)idris_rt_io_file_error(h);
  const char *st = idris_rt_io_errno() != EBADF ? "a stream"
                 : !isNullHandle(idris_rt_io_dir_entry(h)) ? "a directory" : "closed";
  snprintf(o, n, "%s%s", st, left);
  resetErrno();
}
static void fileClose(int64_t h, char *o, size_t n) { closing(idris_rt_io_file_close, h, o, n); }
static void dirClose(int64_t h, char *o, size_t n) { closing(idris_rt_io_dir_close, h, o, n); }
static void handleFree(int64_t h, char *o, size_t n) { closing(idris_rt_io_handle_free, h, o, n); }

static int64_t openWith(const char *name, const char *mode) {
  FILE *f = fopen(in(name), "w");
  fputs(content, f);
  fclose(f);
  const idris_rt_str *p = text(in(name)), *m = text(mode);
  int64_t handle = idris_rt_io_file_open(p, m);
  prop_drop_cell(p);
  prop_drop_cell(m);
  return handle;
}

static Handles fresh(void) {
  Handles h = {{-1, 0, 1, 2, openWith("file", "r+"), openWith("closed", "r"), -1}};
  const idris_rt_str *d = text(in("directory"));
  h.at[6] = idris_rt_io_dir_open(d);
  prop_drop_cell(d);
  idris_rt_io_dir_entry(h.at[6]);
  idris_rt_io_file_close(h.at[5]);
  return h;
}

static void done(const Handles *h) {
  idris_rt_io_file_close(h->at[4]);
  idris_rt_io_dir_close(h->at[6]);
}

static void body(void) {
  buffer = prop_array(16);
  Handles h = fresh();
  say("handles: -1, standard input, output and error, a file, a closed file, a directory\n");
  static const struct { const char *name; Call fn; } ops[] = {
      {"file_read_char", readChar}, {"file_read_line", readLine}, {"file_read_chars 2", readChars2},
      {"file_read_chars 0", readChars0}, {"file_seek_line", seekLine}, {"read_bytes 8 at 4", readBytes8},
      {"eof", endOfFile}, {"file_error", fileError}, {"file_poll", filePoll}, {"file_is_tty", isTty},
      {"file_size", fileSize}, {"file_time", fileTime}, {"dir_entry", dirEntry}, {"dir_entry again", dirEntry},
      {"file_write_line", writeLine}, {"file_write_line of nothing", writeEmptyLine},
      {"write_bytes 3 at 2", writeBytes4}, {"file_flush", fileFlush},
  };
  for (size_t i = 0; i < sizeof ops / sizeof ops[0]; ++i)
    row(ops[i].name, &h, ops[i].fn);
  done(&h);
  static const struct { const char *name; Call fn; } closeOps[] = {
      {"file_close, then", fileClose}, {"dir_close, then", dirClose}, {"handle_free, then", handleFree},
  };
  for (size_t i = 0; i < sizeof closeOps / sizeof closeOps[0]; ++i) {
    h = fresh();
    row(closeOps[i].name, &h, closeOps[i].fn);
    done(&h);
  }
  prop_drop_cell(buffer);
  const char *files[] = {"file", "closed", "input"};
  for (size_t i = 0; i < sizeof files / sizeof files[0]; ++i)
    unlink(in(files[i]));
  rmdir(in("directory"));
  rmdir(directory);
}

IDRIS_RT_TEST_PROGRAM("handles", 256 * 1024);

int main(int argc, char **argv) {
  if (mkdtemp(directory) == NULL) return 2;
  mkdir(in("directory"), 0700);
  int input = open(in("input"), O_RDWR | O_CREAT | O_TRUNC, 0600);
  if (input < 0 || write(input, content, sizeof content - 1) != (ssize_t)(sizeof content - 1) ||
      lseek(input, 0, SEEK_SET) != 0 || dup2(input, 0) != 0)
    return 2;
  close(input);
  idris_rt_test_start(body, argc, argv);
}