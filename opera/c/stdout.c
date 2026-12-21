#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

/* OPERA emits bytes, including a single LF after decimal results. */
static void op_binary_stdout(void) {
#ifdef _WIN32
    if (_setmode(_fileno(stdout), _O_BINARY) == -1) exit(2);
#endif
}
